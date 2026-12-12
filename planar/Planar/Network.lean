import Planar.Address
import Planar.Live
import Planar.Prune
import PortParser.GlobalOddHalving
import PortParser.GlobalTernaryDivision
import PortParser.GlobalContractions

namespace Planar.Network
open Mortality Mortality.OneCounter Mortality.Compiler
open FixedAllocation FixedForward Address Tape

private instance edgeEq {α : Type} [DecidableEq α] : DecidableEq (Edge α) := fun x y =>
  if h : x.source = y.source ∧ x.target = y.target ∧ x.instruction = y.instruction then
    isTrue (by cases x; cases y; exact Edge.mk.injEq .. |>.mpr h)
  else isFalse (fun eq => h (eq ▸ ⟨rfl, rfl, rfl⟩))

/-- Four fixed representatives of the compiler’s arithmetic routines. -/
inductive A | half | third | two | three deriving DecidableEq, Repr

/-- The four arithmetic routine identifiers. -/
def ariths := [A.half, .third, .two, .three]

/-- Position of the representative edge in the original allocation. -/
def A.idx : A → Nat | .half => 24 | .third => 42 | .two => 1 | .three => 37

/-- Representative edge whose private phases implement the routine. -/
def A.edge : A → Edge Nat
  | .half => ⟨14, 13, .divideTwoOdd⟩
  | .third => ⟨29, 28, .divideThreeTwo⟩
  | .two => ⟨2, 1, .contractTwo⟩
  | .three => ⟨26, 25, .contractThree⟩

/-- Entry phase of the arithmetic routine. -/
def A.input (a : A) := boundaryPhase a.edge.source
/-- Exit phase of the arithmetic routine. -/
def A.output (a : A) := boundaryPhase a.edge.target
/-- Letters used by guarded arithmetic witnesses. -/
def A.locals (a : A) := retained a.idx a.edge
/-- Number of private phases owned by the routine. -/
def A.cost : A → Nat | .half => 4 | .third => 6 | .two => 14 | .three => 15
/-- Logical operation of the representative. -/
def A.op : A → Address.Core | .half => .half | .third => .third | .two => .two | .three => .three

theorem indexed (a : A) : (a.edge,a.idx) ∈ fixedProgram.edges.zipIdx := by cases a <;> decide
theorem supported (a : A) : SupportedInstruction a.edge.instruction :=
  fixedEdge_supported (AllocationProperties.indexedEdge_mem (indexed a))

/-- Common phase at which a counter represents a logical configuration. -/
def root := 1000
/-- Entry phase for adding a stride and one. -/
def growSource := 1010
/-- Private scan phase of the addition routine. -/
def growScan := 1011

/-- Entry phase of a shared routine. -/
def input : Address.Core → Nat
  | .half => A.half.input | .third => A.third.input | .two => A.two.input
  | .three => A.three.input | .grow => growSource

/-- Private phase of a residue scanner. -/
def scan (d : Nat) := 1000+d


/-- A generator name denoting one fixed product of physical letters. -/
inductive Atom
  | localOp (a : A) (l : PhysicalTemplate)
  | entry (d : Nat)
  | turn (d : Nat)
  | jump (e : Edge Nat) (j : Nat)
  | back (a : A)
  | growStart | growLoop | growEnd
  deriving DecidableEq

/-- Finite list of permitted generator names. -/
def atoms : List Atom :=
  ariths.flatMap (fun a => a.locals.map (.localOp a)) ++
  [1,2,3].flatMap (fun d => [.entry d,.turn d]) ++
  fixedProgram.edges.flatMap (fun e => (residues e.instruction).map (.jump e)) ++
  ariths.map .back ++ [.growStart,.growLoop,.growEnd]

/-- Physical letters multiplied into a single generator. -/
def Atom.word : Atom → Block
  | .localOp _ l => [l]
  | .entry d => [letter root (scan d) 0 0 0]
  | .turn d => List.replicate (d*stride) (letter (scan d) (scan d) 0 0 0)
  | .jump e j =>
    let s := scan (modulus e.instruction)
    let t := input (core e.instruction)
    List.replicate (exitZeros e.source j) (letter s s 0 0 0) ++ [letter s t 1 0 0] ++
      List.replicate (skip e) (letter t t 0 1 (-1))
  | .back a => [letter a.output root 0 1 (-1)]
  | .growStart => [letter growSource growScan 0 (1-P^(stride+1)) 0]
  | .growLoop => [letter growScan growScan 0 0 0]
  | .growEnd => [letter growScan A.two.output 1 0 0]

/-- Concatenate the physical words of the named generators. -/
def expand (w : List Atom) := w.flatMap Atom.word

/-- Fixed integer matrix alphabet of the shared-routine compiler. -/
def matrices := atoms.map (blockMatrix ∘ Atom.word)
set_option maxRecDepth 100000 in
theorem count : matrices.length + 1 = 502 := by decide

/-- Structural characterization of a permitted generator name. -/
inductive Admitted : Atom → Prop
  | localOp (a : A) {l : PhysicalTemplate} (h : l ∈ a.locals) : Admitted (.localOp a l)
  | entry {d : Nat} (h : d ∈ [1,2,3]) : Admitted (.entry d)
  | turn {d : Nat} (h : d ∈ [1,2,3]) : Admitted (.turn d)
  | jump {e : Edge Nat} {j : Nat} (he : e ∈ fixedProgram.edges) (hj : j ∈ residues e.instruction) :
      Admitted (.jump e j)
  | back (a : A) : Admitted (.back a)
  | growStart : Admitted .growStart
  | growLoop : Admitted .growLoop
  | growEnd : Admitted .growEnd

theorem admitted_iff (x : Atom) : Admitted x ↔ x ∈ atoms := by
  have allA (a : A) : a ∈ ariths := by cases a <;> decide
  constructor
  · intro h
    cases h <;> simp [atoms, List.mem_flatMap, List.mem_map, *] <;> simpa using ‹_ ∈ [1,2,3]›
  · cases x <;> simp [atoms, List.mem_flatMap, List.mem_map] <;> first | intro h | constructor
    case localOp a l => exact fun hl => .localOp a hl
    case entry d => exact .entry (by simpa using h)
    case turn d => exact .turn (by simpa using h)
    case jump e j => exact fun hj => .jump h hj
    case back a => exact .back a

end Planar.Network
