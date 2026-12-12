import Planar.Spells

/-!
# A seven-position cell

A data marker subtracts one from the last bit. It can pass a free cell,
but not a blank. Only at a delimiter can it create the command prefix.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- Meaning of the last digit of a cell. -/
inductive Cell | free | blank | endMark deriving DecidableEq, Repr

namespace Cell

/-- Two initial bits already rule out prefixes across a boundary. -/
def start : List Int := [ink,0]

/-- The same four initial bits in every cell. -/
def lead := start ++ [ink,0]

/-- The final three bits. -/
def last : Cell → Int × Int × Int
  | .free => (1,1,1)
  | .blank => (1,1,0)
  | .endMark => (1,0,0)

/-- Superimpose the marker on the final digit. -/
def digits (c : Cell) (marker : Bool) :=
  let d : Int := if marker then 1 else 0
  lead ++ [ink*c.last.1,ink*c.last.2.1,ink*(c.last.2.2-d)]

theorem ordinary (c : Cell) (marker : Bool) (h : marker = true → c=.free) :
    quiet start (c.digits marker) = true := by
  cases c <;> cases marker <;> first | rfl | simp at h

end Cell

namespace Test
open Cell
variable (t : Test) {v w : Vec2}

/-- A negative digit without a command is fatal. -/
theorem bare (see : Sees v (-ink)) : t.run v ⤳ dead := by
  have miss : Only (-ink) [] := by decide
  exact Reader.wrong see miss.1 miss.2.1

theorem readForbidden (data : Spells v (Cell.blank.digits true) w) : t.run v ⤳ dead := by
  have shape : Spells v ((lead ++ [ink,ink])++[-ink]) w := data
  obtain ⟨u,first,last⟩ := shape.cut
  exact (t.onlySpin _ _ (by rfl) first last.initial).thenDo (t.bare last.initial.head)

end Test
end Planar.Sieve
