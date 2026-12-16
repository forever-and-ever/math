import Planar.RelayCover

/-!
# A binary language independent of the input

Every path starts with lower triangular padding, chooses a sheet,
traverses the score and ends with one fixed shear. The padding will
let the same language ask an exact product question.
-/

namespace Planar.Relay
open Shuttle

/-- Four operations preserving the line through (0,1). -/
inductive Trim
  | lower | raise | stretch | squeeze
  deriving Fintype

/-- A path in the sign cover, including the final shear that puts
(−N,1) into the form (−N,1+N). -/
inductive Thread (p : Base) (g : Scale) : Rail g → Bool → List Bool → Prop
  | done : Thread p g (bottom g) false p.shear
  | step {i a j s w} : Hop g i a j → Thread p g j (across s a) w →
      Thread p g i s (p.token s a ++ w)

/-- A positive spelling of an inverse diagonal dilation. -/
def Base.squeeze (p : Base) := p.turn ++ [true]

/-- Labels of the four padding loops. -/
def Base.pad (p : Base) : Trim → List Bool
  | .lower => p.shear
  | .raise => p.undo
  | .stretch => p.zoom
  | .squeeze => p.squeeze

/-- Translation taking the signed launch point to zero. -/
def Base.origin (p : Base) (g : Scale) (s : Bool) :=
  [true,true,true,true] ++
    if s then Base.copies p.back (p.height (seed g)) else Base.add (p.height (seed g))

/-- Lower triangular padding by positive words. -/
inductive Fringe (p : Base) : List Bool → Prop
  | nil : Fringe p []
  | step (a : Trim) {w} : Fringe p w → Fringe p (p.pad a ++ w)

/-- No query value occurs in this language. -/
def script (p : Base) (g : Scale) : Language Bool :=
  {w | ∃ u s v, Fringe p u ∧ Thread p g (top g) s v ∧ w = u ++ (p.origin g s ++ v)}

namespace Script
noncomputable section

private noncomputable instance : Fintype Seat := Fintype.ofFinite Seat

private inductive Point (g : Scale)
  | start
  | on (i : Rail g) (s : Bool)
  | finish
  deriving Fintype

private inductive Label
  | pad (a : Trim)
  | origin (s : Bool)
  | step (s : Bool) (a : Stroke)
  | done
  deriving Fintype

private def spell (p : Base) (g : Scale) : Label → List Bool
  | .pad a => p.pad a
  | .origin s => p.origin g s
  | .step s a => p.token s a
  | .done => p.shear

private inductive Edge (g : Scale) : Point g → Label → Point g → Prop
  | pad (a : Trim) : Edge g .start (.pad a) .start
  | origin (s : Bool) : Edge g .start (.origin s) (.on (top g) s)
  | step {i j a} (s : Bool) (h : Hop g i a j) :
      Edge g (.on i s) (.step s a) (.on j (across s a))
  | done : Edge g (.on (bottom g) false) .done .finish

private def fromPoint (p : Base) (g : Scale) : Point g → Language Bool
  | .start => script p g
  | .on i s => {w | Thread p g i s w}
  | .finish => {[]}

private theorem nonempty (p : Base) (g : Scale) (a : Label) : spell p g a ≠ [] := by
  cases a with
  | origin s => simp [spell, Base.origin]
  | step s a => exact p.nonempty s a
  | done => simp [spell, Base.shear]
  | pad a =>
    cases a <;> simp [spell, Base.pad, Base.shear, Base.undo, Base.zoom, Base.squeeze, Base.turn]

private theorem split (p : Base) (g : Scale) (q : Point g) (a : Bool) (w : List Bool) :
    a :: w ∈ fromPoint p g q ↔
      ∃ i t u, Edge g q i t ∧ a :: w = spell p g i ++ u ∧ u ∈ fromPoint p g t := by
  constructor
  · intro h
    cases q with
    | finish => exact False.elim (List.cons_ne_nil a w h)
    | start =>
      obtain ⟨u, s, v, left, path, line⟩ := h
      cases left with
      | nil => exact ⟨_, _, v, .origin s, line, path⟩
      | @step label u tail =>
        exact ⟨_, _, _, .pad label, line.trans (List.append_assoc ..),
          u, s, v, tail, path, rfl⟩
    | on i s =>
      change Thread p g i s (a :: w) at h
      generalize a :: w = x at h
      cases h with
      | done => exact ⟨_, _, [], .done, (List.append_nil _).symm, rfl⟩
      | step edge path => exact ⟨_, _, _, .step _ edge, rfl, path⟩
  · rintro ⟨i, t, u, edge, line, hit⟩
    rw [line]
    cases edge with
    | pad a =>
      obtain ⟨b, s, v, left, path, rfl⟩ := hit
      exact ⟨_, s, v, .step a left, path, (List.append_assoc ..).symm⟩
    | origin s => exact ⟨[], s, _, .nil, hit, rfl⟩
    | step s edge => exact Thread.step edge hit
    | done =>
      have done : u = [] := hit
      rw [done, List.append_nil]
      exact Thread.done

end
end Script

/-- The fixed language is regular in the ordinary DFA sense. -/
theorem script_regular (p : Base) (g : Scale) : (script p g).IsRegular := by
  exact regular (Script.fromPoint p g) (Script.spell p g) (Script.nonempty p g)
    (Script.Edge g) (Script.split p g) .start

end Planar.Relay
