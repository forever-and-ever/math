import Planar.RelayDocket

/-!
# All possible leaves after one tick

The checked digit may be zero. In that case a continuation must
advance the elapsed clock; at a nonzero digit it must instead perform
a legal strike. A gate gets the full signed error, not just a bit test.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

namespace Beam

/-- At a continuation the freshly exposed digit has already been paid. -/
def after (m : Rig) (x : Beam) := x.apply ⟨0,m.Z⟩

/-- Before reading a tick, expose the following digit d. -/
def before (m : Rig) (d : ℤ) (x : Beam) := x.apply ⟨m.Z*d,m.Z*m.Z⟩

/-- The full residual of an ordinary gate, including any anticipation. -/
def turn (m : Rig) (d e : ℤ) (later : Bool) : Beam :=
  ⟨d-(e:ℚ)-forecast m.clock later,m.Z⟩

/-- A finish has already paid the negative pulse, and advances one more frame. -/
def last (m : Rig) : Beam := ⟨1-m.dial.edge,m.Z/m.r^m.plate.frame⟩

theorem before_eval (m : Rig) (d : ℤ) (x : Beam) (u : ℚ) :
    (before m d x).eval u = x.eval (m.Z*(d+m.Z*u)) := by
  rw [before,apply_eval]
  congr 1
  rw [eval,mul_add,← mul_assoc]

theorem after_eval (m : Rig) (x : Beam) (u : ℚ) :
    (after m x).eval u = x.eval (m.Z*u) := by
  rw [after,apply_eval]
  congr 1
  rw [eval,zero_add]

theorem turn_eval (m : Rig) (d e : ℤ) (later : Bool) (u : ℚ) :
    (turn m d e later).eval u = d+m.Z*u-e-forecast m.clock later := by
  rw [turn,eval]
  ring

theorem last_eval (m : Rig) (u : ℚ) :
    (last m).eval u = ((↑(-1 : ℤ)+m.Z*u)+1)/m.r^m.plate.frame+(1-m.dial.edge) := by
  rw [last,eval,Int.cast_neg,Int.cast_one]
  ring

end Beam

/-- All points at the first tick of a new cursor. -/
def positions (m : Rig) (g : Scale) (target : ℕ) (table : List Docket) : Sites :=
  fun s x z => if s = .band .reflection then x = input m.dial z else
    ∃ a ∈ table, Serves g target a s 0 ∧ ∃ y ∈ a.ports, x = y.eval z

/-- Local continuation rule on a table. -/
def ContinueAt (m : Rig) (g : Scale) (target : ℕ) (table : List Docket)
    (a : Docket) (d : ℤ) (y : Beam) :=
  ∃ b ∈ table, (∃ x ∈ b.ports, y = Beam.after m x) ∧
    (d = 0 ∧ Serves g target b a.cursor (a.elapsed+1) ∨
      d ≠ 0 ∧ b.cursor ≠ .band .reflection ∧
        Strike g a.cursor (a.elapsed+1) d b.cursor ∧ Serves g target b b.cursor 0)

/-- A gate may occur before the actual first pulse, or exactly there.
The extra half tick is available only at a genuine terminal address. -/
def GateAt (m : Rig) (g : Scale) (target : ℕ) (a : Docket) (d : ℤ) (z : Beam) :=
  (∃ e later, Order g target a.cursor (a.elapsed+1) e later ∧
    z = Beam.turn m d e later) ∨
  (a.cursor = .band .reflection ∧ a.elapsed+1 = target ∧ d = -1 ∧ z = Beam.last m)

/-- Finitely many trees on each table row, and one for the initial launch. -/
structure Patrol (m : Rig) (g : Scale) (target : ℕ) (table : List Docket) : Prop where
  opening : root m ∈ table
  launch : Panel m (fun _ => False) (fun z => z = Beam.fixed (-m.Z^(seed g))) true
    (Beam.fixed (input m.dial (1+m.dial.edge)))
  panels : ∀ a ∈ table, ∀ x ∈ a.ports, ∀ d : ℤ, |d| < 100 →
    Panel m (ContinueAt m g target table a d) (GateAt m g target a d) true
      (Beam.before m d x)

end Planar.Relay
