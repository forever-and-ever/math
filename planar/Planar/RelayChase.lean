import Planar.RelayAtom

/-!
# Traversing the spacers between protected regions

The first atom may be the initial digit of the segment. All others
are preceded by ones. A window specifies an atom and the number of
extra ones beyond the five reserved by the spacer.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge Beam

/-- One atom and its spacer. -/
abbrev Window := Atom × ℕ

namespace Window

/-- The value before any action on the atom or its spacer. -/
def point (m : Rig) (w : Window) (x : Beam) :=
  w.1.aperture m (spacer m w.2 x)

/-- All atoms and spacers from left to right. -/
def roll (m : Rig) : List Window → Beam → Beam
  | [], x => x
  | w::l, x => point m w (roll m l x)

/-- A choice of all socket bits passed every isolated test. -/
def Pass (l : List Window) := ∀ w ∈ l, w.1.Pass

/-- Local hypotheses for all the protected windows, with no restrictions
on whether the isolated checks will pass. -/
structure Bounded (m : Rig) (l : List Window) (x : Beam) : Prop where
  charge : Paid m x
  edge : EdgeBack m x
  width : ∀ w ∈ l, Atom.Sized m w.1
  inner : ∀ w ∈ l.tail, w.1.Interior

variable {m : Rig} {x : Beam} {l t : List Window} {w : Window}
  {leave gate : Beam → Prop} {strict : Bool}

theorem roll_append (m : Rig) (l t : List Window) (x : Beam) :
    roll m (l++t) x = roll m l (roll m t x) := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.cons_append,roll,roll,ih]

theorem roll_injective (m : Rig) (l : List Window) : Function.Injective (roll m l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons w l ih =>
    exact (Atom.injective m w.1).comp ((spacer_injective m w.2).comp ih)

theorem Pass.join (h : Pass l) (k : Pass t) : Pass (l++t) :=
  fun i mem => (List.mem_append.mp mem).elim (h i) (k i)

theorem Bounded.tail (h : Bounded m (w::l) x) : Bounded m l x :=
  ⟨h.charge,h.edge,fun i mem => h.width i (List.mem_cons_of_mem _ mem),
    fun i mem => h.inner i (List.mem_of_mem_tail mem)⟩

theorem Bounded.suffix (h : Bounded m (l++t) x) : Bounded m t x := by
  induction l with
  | nil => exact h
  | cons w l ih => exact ih h.tail

theorem Bounded.bill (h : Bounded m l x) (space : Room m) : Paid m (roll m l x) := by
  induction l with
  | nil => exact h.charge
  | cons w l ih =>
    have ok := h.width w List.mem_cons_self
    exact ((ih h.tail).padded space w.2 w.1.active).stack (ok.digits space)

theorem Bounded.next (h : Bounded m (w::l) x) (space : Room m) :
    EdgeBack m (roll m l x) := by
  cases l with
  | nil => exact h.edge
  | cons v t =>
    have ok := h.tail.width v List.mem_cons_self
    exact ok.edge space (h.inner v List.mem_cons_self) (h.tail.tail.bill space) v.2

theorem Bounded.spacer (h : Bounded m (w::l) x) (space : Room m)
    (p : Panel m leave gate false (roll m l x)) :
    Panel m leave gate false (Beam.spacer m w.2 (roll m l x)) :=
  .ones (h.next space) p

theorem Bounded.back (h : Bounded m (w::l) x) (space : Room m) :
    SafeBack m (undo m w.1.active (Beam.spacer m w.2 (roll m l x))) :=
  (h.tail.bill space).shelter space _ _

theorem Bounded.forced (h : Bounded m (w::l) x) (space : Room m)
    (fixed : ∀ b, w.1 ≠ .button b)
    (next : w.1.Pass → Panel m leave gate false (roll m l x)) :
    Panel m leave gate strict (roll m (w::l) x) := by
  have tail := fun test => h.spacer space (next test)
  have back := h.back space
  have cap := h.width w List.mem_cons_self
  obtain ⟨a,k⟩ := w
  cases a with
  | field d => exact .field (Fits.cap cap) back tail
  | pair d e => exact .pair cap back (tail trivial)
  | first d => exact .start (Fits.cap cap) back tail
  | frame d =>
    refine .frame (Fits.cap cap) back (fun ok => ?_)
    rw [show (Atom.frame d,k).1.active = true from rfl,undo_true]
    exact tail ok
  | button b => exact (fixed b rfl).elim

end Window
end Planar.Relay
