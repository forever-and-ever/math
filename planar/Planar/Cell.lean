import Planar.Spells
import Planar.Dispatch

/-!
# A seven-position cell

Permitted addresses, blank ones and the end of the table have different
three-digit endings. A data marker subtracts one from the last digit.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- Meaning of the last digit of a cell. -/
inductive Cell | free | blank | endMark deriving DecidableEq, Repr

namespace Cell
/-- Entry of the lead-in shared by every cell. -/
def start (post : Bool) : List Int :=
  if post then [2*ink,ink] else [ink,0]

/-- Four leading positions, including the guard of an initial agreement. -/
def lead (post : Bool) : List Int :=
  start post ++ if post then [2*ink,2*ink] else [ink,ink]

/-- The ending distinguishes a permitted position from a delimiter. -/
def last : Cell → Int × Int × Int
  | .free => (0,0,1)
  | .blank => (1,1,0)
  | .endMark => (0,1,0)

/-- All seven physical digits. The marker flag denotes the last cell of
one data turn. The post flag translates every digit by one. -/
def digits (c : Cell) (post marker : Bool) :=
  let b : Int := if post then 1 else 0
  let d : Int := if marker then 1 else 0
  lead post ++ [ink*(b+c.last.1),ink*(b+c.last.2.1),ink*(b+c.last.2.2-d)]

/-- Three cells have special endings; every other position has only a rotation. -/
theorem ordinary (c : Cell) (post marker : Bool)
    (h : marker = true → post = true ∧ c≠.endMark) :
    quiet (start post) (c.digits post marker) = true := by
  cases c <;> cases post <;> cases marker <;> first | rfl | simp at h

end Cell

namespace Test
open Cell
variable (t : Test) {v w : Vec2}

theorem readOrdinary {c : Cell} {post marker : Bool}
    (h : marker = true → post = true ∧ c≠.endMark)
    (data : Spells v (c.digits post marker) w) (after : Window w (start post)) :
    t.run v ⤳ t.run w := t.onlySpin _ _ (ordinary c post marker h) data after

theorem readForbidden {c : Cell} (bad : c ≠ .free)
    (data : Spells v (c.digits false true) w) : t.run v ⤳ dead := by
  have head : c.digits false true = (lead false ++ [ink*c.last.1,ink*c.last.2.1])++[-ink] := by
    cases c <;> first | rfl | exact False.elim (bad rfl)
  rw [head] at data
  obtain ⟨u,first,last⟩ := data.cut
  have normal : quiet [-ink] (lead false ++ [ink*c.last.1,ink*c.last.2.1]) = true := by
    cases c <;> rfl
  have miss : Only (-ink) [] := by decide
  exact (t.onlySpin _ _ normal first last.initial).thenDo
    (Reader.wrong last.initial.head miss.1 miss.2.1)

theorem switch (data : Spells v [ink,0,0,0] w) :
    t.run v ⤳ fork (t.run w) (t.run ((Pipe.shift Q).act w)) := by
  have switch : SameLine ((t.reader.deck.tile .agree).act v) ((Pipe.shift Q).act w) :=
    data.read _
  refine ⟨fun k hit => ?_,fun win => win.elim (t.rotations (by rfl) data) (t.send switch)⟩
  rcases t.options data.initial hit with bad | ⟨a,ha,m,lt,rest⟩
  · exact False.elim (Bool.false_ne_true bad.1)
  change a ∈ [Key.one,.agree] at ha
  rcases List.mem_cons.mp ha with rfl|h
  · cases data with
    | cons _ step tail =>
      rw [t.rotate (.inr (.inl rfl))] at rest
      have after := t.onlySpin _ [] (by rfl) tail (.nil _)
      exact .inl (after.1 k (Reader.Hit.weaken lt.le (rest.transfer step)))
  · obtain rfl : a = .agree := List.mem_singleton.mp h
    exact .inr (Reader.Hit.weaken lt.le (rest.transfer switch))

theorem readAgreement {k : Nat} (data : Spells v (Cell.free.digits false true) w)
    (hit : t.reader.Hit k v) :
    ∃ m < k, t.reader.Hit m w ∨ t.reader.Hit m ((Pipe.shift Q).act w) := by
  have first : Spells v ([ink,0,ink]++[ink,0,0,0]) w := data
  obtain ⟨u,left,right⟩ := first.cut
  obtain ⟨m,lt,next⟩ := t.shorter _ _ (g := ink) (by rfl) left right.initial hit
  exact ⟨m,lt,(t.switch right).1 m next⟩

end Test
end Planar.Sieve
