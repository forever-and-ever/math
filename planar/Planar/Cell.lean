import Planar.Spells

/-!
# A thirteen-position cell

The last bit is one exactly at allowed, nonterminal addresses.
The final six bits before the marker recognize the delimiter.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- Three kinds of cells. -/
inductive Cell | free | blank | endMark deriving DecidableEq, Repr

namespace Cell

/-- The common six bits at the beginning of every cell. -/
def lead := [false,true,false,false,true,false]

/-- The word preceding a marker. -/
def body (c : Cell) :=
  lead ++ [c==.endMark,false,true,false,true,false]

/-- The thirteen bits of a readable cell, including a possible pulse. -/
def bits (c : Cell) (marker : Bool) := c.body ++ [c==.free && !marker]

/-- A marker subtracts a unit of ink. -/
def digits (c : Cell) (marker : Bool) :=
  c.body.map dye ++ [ink*((if c==.free then 1 else 0) - (if marker then 1 else 0))]

theorem ordinary (c : Cell) (marker : Bool) (h : marker → c=.free) :
    c.digits marker = (c.bits marker).map dye := by
  cases marker with
  | false => cases c <;> rfl
  | true => rw [h rfl]; rfl

theorem allowed (c : Cell) (b : Bool) : Chart.segment 0 (c.bits b) = true := by
  cases c <;> cases b <;> decide

end Cell

theorem Test.readForbidden {v w : Vec2} {k : Nat} {t : Test} {h : List Bool}
    (data : Spells v (Cell.blank.digits true) w)
    (hist : Chart.table.Seen 0 h) (hit : Hit t k h v) : False := by
  have shape : Spells v (Cell.blank.body.map dye ++ [-ink]) w := data
  obtain ⟨u,first,last⟩ := shape.cut
  obtain ⟨n,_,atEnd,run⟩ := sweep (by decide) first hist hit
  have see : Reads u (-1) := ⟨by rw [mul_neg_one]; exact last.head,by decide,by decide⟩
  have bad : ¬ Key.stop <:+ h ++ Cell.blank.body := by
    intro suffix
    have take := List.suffix_of_suffix_length_le suffix (List.suffix_append _ _) (show Key.stop.length≤Cell.blank.body.length by decide)
    exact (by decide : ¬Key.stop <:+ Cell.blank.body) take
  rcases run.peel see with stop|⟨a,eq,ready,_⟩
  · exact bad stop.2.1
  · have ok : a ∈ Chart.table.options 12 (-1) := by
      rw [Chart.options,List.mem_filter]
      exact ⟨a.mem,by rw [← eq,Bool.and_eq_true]; exact ⟨by decide,atEnd.suffix ready⟩⟩
    change a ∈ [Key.issue .rise,Key.issue .pick] at ok
    rcases List.mem_cons.mp ok with rfl|only
    · exact bad ready
    · obtain rfl := List.mem_singleton.mp only
      exact bad ready

end Planar.Sieve
