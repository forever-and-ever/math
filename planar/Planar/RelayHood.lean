import Planar.RelayShade

/-!
# The four digits beyond an atom

Each atom has a spacer of at least five ones. Even after undoing
an activation the first four remain unchanged.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge

namespace Beam

/-- The gap after a field. -/
def spacer (m : Rig) (k : ℕ) (x : Beam) := prepend m (List.replicate (k+5) 1) x

/-- Pay for the tail of a write if this position is active. -/
def undo (m : Rig) (active : Bool) (x : Beam) := if active then x.add (-m.ink) else x

variable {m : Rig} {x y : Beam} {k : ℕ}

theorem spacer_injective (m : Rig) (k : ℕ) : Function.Injective (spacer m k) :=
  prepend_injective m _

theorem undo_injective (m : Rig) (active : Bool) : Function.Injective (undo m active) := by
  cases active with
  | true => exact add_injective _
  | false => exact fun _ _ h => h

theorem undo_true (m : Rig) (x : Beam) : (undo m true x).add m.ink = x :=
  x.add_inverse _

theorem prepend_shift (m : Rig) (ds : List ℤ) (x : Beam) (b : ℚ) :
    (prepend m ds x).add (m.r^ds.length*b) = prepend m ds (x.add b) := by
  apply ext_eval
  intro u
  rw [add_eval,prepend_eval,prepend_eval,add_eval]
  induction ds with
  | nil => simp [pack]
  | cons d ds ih =>
    rw [pack,pack,← ih,List.length_cons,pow_succ',Rig.r]
    ring

theorem Paid.hood (p : Paid m x) (space : Room m) (k : ℕ) (active : Bool) :
    ∃ y, Paid m y ∧ undo m active (spacer m k x) = prepend m [1,1,1,1] y := by
  have split : List.replicate (k+5) (1:ℤ) = [1,1,1,1]++[1]++List.replicate k 1 := by
    simp only [List.replicate_succ]
    rfl
  rw [spacer,split,List.append_assoc,prepend_append,prepend_append]
  have charge := (p.ones space k).extend (space.bit (d := 1) (.inr rfl))
  cases active with
  | false => exact ⟨_,(p.ones space k).digit (space.bit (.inr rfl)),rfl⟩
  | true =>
    obtain ⟨b,hb,line⟩ := space.spare
    have eq : -m.ink = m.r^([1,1,1,1] : List ℤ).length * (-b) := by rw [line,mul_neg]; rfl
    rw [undo,if_pos rfl,eq,prepend_shift]
    refine ⟨(prepend m [1] (prepend m (List.replicate k 1) x)).add (-b),?_,rfl⟩
    exact ⟨(charge.1.add hb.neg).relax (by linarith),charge.2⟩

theorem Paid.shelter (p : Paid m x) (space : Room m) (k : ℕ) (active : Bool) :
    SafeBack m (undo m active (spacer m k x)) := by
  obtain ⟨y,q,eq⟩ := p.hood space k active
  have one := m.account.one
  exact ⟨1,1,1,1,y,by decide,one,by decide,one,by decide,one,by decide,one,q,eq⟩

theorem Paid.padded (p : Paid m x) (space : Room m) (k : ℕ) (active : Bool) :
    Paid m (undo m active (spacer m k x)) := by
  obtain ⟨y,q,eq⟩ := p.hood space k active
  rw [eq]
  exact q.ones space 4

theorem Paid.protected (p : Paid m x) (space : Room m) (k : ℕ) (active : Bool) :
    ∃ y, Paid m y ∧ undo m active (spacer m k x) = prepend m [1] y := by
  obtain ⟨y,q,eq⟩ := p.hood space k active
  exact ⟨_,q.ones space 3,by rw [eq,← prepend_append]; rfl⟩

end Beam
end Planar.Relay
