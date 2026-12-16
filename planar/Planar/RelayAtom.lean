import Planar.RelayHood

/-!
# Atoms of a settled frame

A frame is evaluated with all socket decisions provisionally fixed.
The aperture of an atom is its value before any local writes. The
frame and the live socket remove the cost of one write from that value.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge Beam

/-- A protected region and its proposed decision. Frame digits
are recorded before the compulsory write. -/
inductive Atom
  | field (d : ℤ)
  | pair (d e : ℤ)
  | button (active : Bool)
  | first (d : ℤ)
  | frame (d : ℤ)
  deriving DecidableEq

namespace Atom

/-- The raw window before any local write. -/
def raw : Atom → List ℤ
  | .field d => [0,d,1]
  | .pair d e => [0,d,e,1]
  | .button _ => socket
  | .first d => filled d
  | .frame d => 0::hollow d

/-- Whether the stroke on the first digit makes a write. -/
def active : Atom → Bool
  | .button b => b
  | .frame _ => true
  | _ => false

/-- The numerical hypothesis, independent of bit tests. Adjacent fields
are used only where both bits are supplied by earlier frames. -/
def Sized (m : Rig) : Atom → Prop
  | .button _ => True
  | .pair d e => Binary [d,e]
  | .first d | .field d | .frame d => Fits m d

/-- The actual bit tests, including the adjustment to the first digit
of a frame. -/
def Pass : Atom → Prop
  | .first d | .field d => d = 0 ∨ d = 1
  | .frame d => d+1 = 0 ∨ d+1 = 1
  | .pair _ _ | .button _ => True

/-- An atom which may be preceded by ordinary ones. -/
def Interior : Atom → Prop
  | .first _ => False
  | _ => True

/-- Value before the atom, given the value beyond its window. -/
def aperture (m : Rig) (a : Atom) (x : Beam) := prepend m a.raw (undo m a.active x)

variable {m : Rig} {a : Atom} {x : Beam}

theorem injective (m : Rig) (a : Atom) : Function.Injective (aperture m a) :=
  (prepend_injective m a.raw).comp (undo_injective m a.active)

theorem Sized.digits (h : Sized m a) (space : Room m) : ∀ d ∈ a.raw, Fits m d := by
  have one := space.bit (d := 1) (.inr rfl)
  have zero := space.bit (d := 0) (.inl rfl)
  have neg : Fits m (-1) := space.minimum
  cases a with
  | pair d e =>
    have bits : (d=0 ∨ d=1) ∧ (e=0 ∨ e=1) := by simpa [Sized,Binary] using h
    simp [raw,zero,one,space.bit bits.1,space.bit bits.2]
  | first | field | frame | button =>
    simp only [Sized] at h
    simp [raw,socket,filled,hollow,zero,one,neg,h]

theorem Sized.edge (h : Sized m a) (space : Room m) (good : Interior a)
    (tail : Paid m x) (k : ℕ) : EdgeBack m (aperture m a (spacer m k x)) := by
  have unit := m.account.one
  have neg : Fits m (-1) := space.minimum
  have one := space.bit (d := 1) (.inr rfl)
  have zero := space.bit (d := 0) (.inl rfl)
  have pay := tail.padded space k a.active
  cases a with
  | first => exact good.elim
  | field d =>
    obtain ⟨y,t,eq⟩ := tail.protected space k false
    refine ⟨0,d,1,1,y,le_rfl,by simp,Fits.cap h,unit,unit,?_,t,?_⟩
    · simp [Safe]
    · rw [aperture,show (field d).active = false from rfl,eq,← prepend_append]
      rfl
  | pair d e =>
    have bits : (d=0 ∨ d=1) ∧ (e=0 ∨ e=1) := by simpa [Sized,Binary] using h
    refine ⟨0,d,e,1,_,le_rfl,by simp,(space.bit bits.1).cap,(space.bit bits.2).cap,
      unit,?_,pay,rfl⟩
    rcases bits with ⟨rfl|rfl,rfl|rfl⟩ <;> simp [Safe]
  | frame d =>
    let t := List.replicate 17 (-1 : ℤ) ++ [1]
    have fund := pay.stack (ds := t) (by simp [t,neg,one])
    refine ⟨0,d,0,-1,_,le_rfl,by simp,Fits.cap h,by simp,neg.cap,?_,fund,?_⟩
    · simp [Safe]
    · rw [← prepend_append]
      rfl
  | button b =>
    let t := List.replicate 17 (0 : ℤ) ++ [1]
    have fund := pay.stack (ds := t) (by simp [t,zero,one])
    refine ⟨0,0,0,0,_,le_rfl,by simp,by simp,by simp,by simp,?_,fund,?_⟩
    · simp [Safe]
    · rw [← prepend_append]
      rfl

end Atom
end Planar.Relay
