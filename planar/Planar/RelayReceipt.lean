import Planar.RelaySettled

/-!
# A settled row supplies its own payment

The same digits used in the linear equality spell a physical word
when all the tests pass. At a socket or frame the first zero can pay
for the sole write in that atom.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge Beam

namespace Fare

/-- Plain read of a binary string. -/
def plain (ds : List ℤ) : List ReturnHinge.Stroke :=
  ds.map fun d => if d = 0 then .dark else .bright

/-- Place a write at the leading zero of a settled region. -/
def letters (fire : Bool) (ds : List ℤ) : List ReturnHinge.Stroke :=
  if fire then .fire :: plain ds.tail else plain ds

variable {m : Rig} {a : Atom} {x : Beam} {ds : List ℤ}

theorem append (m : Rig) (l t : List ReturnHinge.Stroke) (x : Beam) :
    pull m (l++t) x = pull m l (pull m t x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,pull,pull,ih]

theorem plain_eq (m : Rig) (x : Beam) (good : Binary ds) :
    pull m (plain ds) x = prepend m ds x := by
  induction ds with
  | nil => exact (prepend_nil m x).symm
  | cons d ds ih =>
    have next := ih good.tail
    rw [plain,List.map_cons,← plain,pull,next]
    apply ext_eval
    intro u
    rw [prepend_eval,pack,← prepend_eval]
    rcases good d List.mem_cons_self with rfl|rfl <;>
      simp [eval,ReturnHinge.Stroke.bit,ReturnHinge.Stroke.fee,Rig.r] <;> ring

theorem letters_eq (m : Rig) (x : Beam) (b : Bool) (good : Binary ds)
    (start : b = true → ∃ l, ds = 0::l) (u : ℚ) :
    (pull m (letters b ds) x).eval u + (if b then m.r*m.dial.mask else 0) =
      pack m.q ds (x.eval u) := by
  cases b with
  | false => rw [letters,if_neg (by decide),plain_eq m x good,prepend_eval,if_neg (by decide),add_zero]
  | true =>
    obtain ⟨l,rfl⟩ := start rfl
    rw [letters,if_pos rfl,List.tail_cons,pull,plain_eq m x good.tail,if_pos rfl,pack,
      ← prepend_eval]
    simp only [eval,ReturnHinge.Stroke.bit,ReturnHinge.Stroke.fee,Int.cast_zero,Rig.r]
    ring

end Fare

namespace Atom

/-- A payment for the atom, before spacer digits. -/
def strokes (a : Atom) := Fare.letters a.active a.settled

theorem first_zero (a : Atom) (h : a.active = true) : ∃ l, a.settled = 0::l := by
  cases a with
  | frame => exact ⟨_,rfl⟩
  | button b => cases b <;> exact ⟨_,rfl⟩
  | pair | field | first => contradiction

theorem count (a : Atom) : a.strokes.length = a.settled.length := by
  rw [strokes,Fare.letters]
  split
  next h =>
    obtain ⟨l,eq⟩ := a.first_zero h
    simp [eq,Fare.plain]
  next => simp [Fare.plain]

theorem pays {m : Rig} {a : Atom} (ok : a.Sized m) (pass : a.Pass) (x : Beam) :
    Fare.pull m a.strokes x = a.aperture m x := by
  exact ext_eval fun u => add_right_cancel
    ((Fare.letters_eq m x a.active (test ok pass) a.first_zero u).trans (a.fire m x u).symm)

end Atom

namespace Window

/-- The word paid by all windows of a row. -/
def strokes : List Window → List ReturnHinge.Stroke
  | [] => []
  | w::l => w.1.strokes ++ Fare.plain (List.replicate (w.2+5) 1) ++ strokes l

theorem count (l : List Window) : (strokes l).length = (display l).length := by
  induction l with
  | nil => rfl
  | cons w l ih => simp only [strokes,display,List.length_append,ih,Atom.count,Fare.plain,
      List.length_map]

theorem receipt {m : Rig} {l : List Window} (valid : ∀ w ∈ l, Atom.Sized m w.1)
    (pass : Pass l) (x : Beam) : Fare.pull m (strokes l) x = roll m l x := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have yes := Atom.pays (valid w List.mem_cons_self) (pass w List.mem_cons_self)
    have plain : Binary (List.replicate (w.2+5) 1) := by simp [Binary]
    have tail := ih (fun _ h => valid _ (List.mem_cons_of_mem _ h))
      (fun _ h => pass _ (List.mem_cons_of_mem _ h))
    rw [strokes,Fare.append,Fare.append,tail,Fare.plain_eq m _ plain,yes]
    rfl

end Window
end Planar.Relay
