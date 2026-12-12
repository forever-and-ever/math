import Planar.Guard

/-!
# Reading a block of table digits

An ordinary block admits only rotations. The check includes the first
digits of the next block so that a guard cannot straddle their boundary.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- A window with the remaining point specified as well. -/
inductive Spells : Vec2 → List Int → Vec2 → Prop
  | nil {v w} (eq : SameLine v w) : Spells v [] w
  | cons {v w u : Vec2} {d : Int} {ds : List Int} (seen : Sees v d)
      (step : SameLine ((Pipe.cut d).act v) u) (tail : Spells u ds w) : Spells v (d::ds) w

namespace Spells
variable {v w u : Vec2} {xs ys : List Int}

theorem append (a : Spells v xs w) (b : Spells w ys u) : Spells v (xs++ys) u := by
  induction a with
  | nil eq =>
    cases b with
    | nil eq' => exact .nil (eq.trans eq')
    | cons s step rest => exact .cons (s.same eq) ((Pipe.congruent _ eq).trans step) rest
  | cons seen step _ ih => exact .cons seen step (ih b)

theorem window (a : Spells v xs w) (b : Window w ys) : Window v (xs++ys) := by
  induction a with
  | nil eq => exact b.change eq
  | cons seen step _ ih => exact .cons seen step (ih b)

theorem initial (a : Spells v xs w) : Window v xs := by
  simpa using a.window (.nil _)

theorem read (a : Spells v xs w) (f : Pipe) :
    SameLine ((Pipe.read xs f).act v) (f.act w) := by
  induction a with
  | nil eq => exact Pipe.congruent _ eq
  | cons _ step _ ih => exact Pipe.follow step ih

/-- Split a readable word at a prescribed position. -/
theorem cut (h : Spells v (xs++ys) w) : ∃ u, Spells v xs u ∧ Spells u ys w := by
  induction xs generalizing v with
  | nil => exact ⟨_,.nil (.refl _),h⟩
  | cons d ds ih =>
    cases h with
    | cons seen step tail =>
      obtain ⟨u,first,last⟩ := ih tail
      exact ⟨u,.cons seen step first,last⟩

end Spells

/-- The rotation associated to a table digit. -/
def spin (g : Int) : Key := if g=0 then .zero else if g=ink then .one else .two

theorem spin_key (g : Int) : spin g = .zero ∨ spin g = .one ∨ spin g = .two := by
  unfold spin
  split
  · exact .inl rfl
  · split <;> simp

/-- Only the ordinary single-digit rotations can start anywhere in xs,
given the ensuing digits ys. -/
def quiet (ys : List Int) : List Int → Bool
  | [] => true
  | g::gs => (spin g).guard == g && !Window.fits (g::gs++ys) Key.stop &&
      (enabled (g::gs++ys) == [spin g]) && quiet ys gs

namespace Test
variable (t : Test) {xs ys : List Int} {v w : Vec2}

theorem onlySpin (xs ys : List Int) (law : quiet ys xs = true)
    (data : Spells v xs w) (after : Window w ys) : t.run v ⤳ t.run w := by
  induction xs generalizing v with
  | nil =>
    cases data with
    | nil eq => exact t.reader.same eq
  | cons d ds ih =>
    simp only [quiet, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at law
    obtain ⟨⟨⟨guard,off⟩,choices⟩,ok⟩ := law
    have win := data.window after
    cases data with
    | @cons _ _ u _ _ see step tail =>
      refine Routes.thenDo ?_ (ih ok tail)
      have shift : SameLine ((t.reader.deck.tile (spin d)).act v) u := by
        rw [t.rotate (spin_key d), guard]
        exact step
      refine ⟨fun n hit => ?_,t.send shift⟩
      rcases t.options win hit with stop | ⟨a,ha,m,lt,rest⟩
      · exact False.elim (Bool.false_ne_true (off.symm.trans stop.1))
      · obtain rfl : a=spin d := by
          have mem : a ∈ enabled (d::ds ++ ys) := ha
          simpa only [choices,List.mem_singleton] using mem
        exact Reader.Hit.weaken lt.le (rest.transfer shift)

/-- A nonempty ordinary prefix consumes at least one physical letter. -/
theorem shorter {g : Int} {k : Nat} (gs ys : List Int) (law : quiet ys (g::gs) = true)
    (data : Spells v (g::gs) w) (after : Window w ys) (hit : t.reader.Hit k v) :
    ∃ m < k, t.reader.Hit m w := by
  simp only [quiet, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at law
  obtain ⟨⟨⟨guard,off⟩,choices⟩,ok⟩ := law
  rcases t.options (data.window after) hit with stop | ⟨a,ha,m,lt,rest⟩
  · exact False.elim (Bool.false_ne_true (off.symm.trans stop.1))
  · have mem : a ∈ enabled (g::gs ++ ys) := ha
    obtain rfl : a=spin g := by simpa only [choices,List.mem_singleton] using mem
    rw [t.rotate (spin_key g),guard] at rest
    cases data with
    | cons _ step tail =>
      exact ⟨m,lt,(t.onlySpin _ _ ok tail after).1 m (rest.transfer step)⟩

theorem rotations (law : xs.all (fun d => (spin d).guard == d) = true)
    (data : Spells v xs w) (win : (t.run w).succeeds) : (t.run v).succeeds := by
  induction data with
  | nil eq => exact (t.reader.same eq).2 win
  | @cons v w u d ds _ step _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at law
    refine t.send (a := spin d) ?_ (ih law.2 win)
    rw [t.rotate (spin_key _), law.1]
    exact step

end Test
end Planar.Sieve
