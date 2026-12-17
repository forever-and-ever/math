import Planar.RelayBackstop

/-!
# One inference in a panel derivation
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

open Beam

/-- One non-stop rule, with precisely the immediate obligations
on successor beams. -/
def Clue (m : Rig) (tail gate : Beam → Prop) (x : Beam) :=
  (∃ y k, x = prepend m (List.replicate (k+1) 1) y ∧ EdgeBack m y ∧ tail y) ∨
  (∃ y d, x = prepend m [0,d,1] y ∧ d.natAbs ≤ m.radius ∧ SafeBack m y ∧
    (d = 0 ∨ d = 1 → tail y)) ∨
  (∃ y d b, x = prepend m [0,d,b,1] y ∧ Binary [d,b] ∧ SafeBack m y ∧ tail y) ∨
  (∃ y, x = prepend m socket y ∧ SafeBack m y ∧ tail y ∧ tail (y.add m.ink)) ∨
  (∃ y d, x = prepend m (filled d) y ∧ d.natAbs ≤ m.radius ∧ SafeBack m y ∧
    (d = 0 ∨ d = 1 → tail y)) ∨
  (∃ y d, x = prepend m (0::hollow d) y ∧ d.natAbs ≤ m.radius ∧ SafeBack m y ∧
    (d+1 = 0 ∨ d+1 = 1 → tail (y.add m.ink))) ∨
  (∃ y z d, x = prepend m (1::hollow d) y ∧ d.natAbs ≤ m.radius ∧ SafeBack m y ∧
    (prepend m (hollow d) y).add m.dial.mask = sink m z ∧ gate z)

variable {m : Rig} {leave gate tail post : Beam → Prop} {x : Beam}

theorem Clue.map (h : Clue m tail gate x) (le : ∀ y, tail y → post y) :
    Clue m post gate x := by
  rcases h with ⟨y,k,rfl,b,t⟩|⟨y,d,rfl,c,b,t⟩|⟨y,d,e,rfl,c,b,t⟩|⟨y,rfl,b,t,s⟩|
    ⟨y,d,rfl,c,b,t⟩|⟨y,d,rfl,c,b,t⟩|exit
  · exact .inl ⟨y,k,rfl,b,le _ t⟩
  · exact .inr (.inl ⟨y,d,rfl,c,b,fun h => le _ (t h)⟩)
  · exact .inr (.inr (.inl ⟨y,d,e,rfl,c,b,le _ t⟩))
  · exact .inr (.inr (.inr (.inl ⟨y,rfl,b,le _ t,le _ s⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨y,d,rfl,c,b,fun h => le _ (t h)⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨y,d,rfl,c,b,fun h => le _ (t h)⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr exit)))))

theorem Clue.sound (h : Clue m tail gate x) {strict : Bool}
    (step : ∀ y, tail y → Panel m leave gate false y) : Panel m leave gate strict x := by
  rcases h with ⟨y,k,rfl,b,t⟩|⟨y,d,rfl,c,b,t⟩|⟨y,d,e,rfl,c,b,t⟩|⟨y,rfl,b,t,s⟩|
    ⟨y,d,rfl,c,b,t⟩|⟨y,d,rfl,c,b,t⟩|⟨y,z,d,rfl,c,b,eq,e⟩
  · exact .ones b (step _ t)
  · exact .field c b (fun h => step _ (t h))
  · exact .pair c b (step _ t)
  · exact .choose b (step _ t) (step _ s)
  · exact .start c b (fun h => step _ (t h))
  · exact .frame c b (fun h => step _ (t h))
  · exact .endAt c b eq e

end Search

end

end Planar.Relay
