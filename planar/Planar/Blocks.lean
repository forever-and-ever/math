import Planar.Seed
import Planar.Base
import Mathlib.Tactic.Tauto

/-! Integer products of physical words, in application order. -/

namespace Planar
open Mortality Mortality.Compiler FixedAllocation

/-- A word of physical templates, in application order. -/
abbrev Block := List PhysicalTemplate

/-- The integer product implementing a block. -/
def blockMatrix (b : Block) := intMatrixWordProduct (b.map (PhysicalTemplate.matrix codingPrime))

/-- The rational projective action of one template at the coding prime. -/
def interpret (t : PhysicalTemplate) := (t.matrix codingPrime).cast

theorem block_cast (b : Block) :
    (blockMatrix b).cast = matrixWordProduct (b.map interpret) := by
  rw [blockMatrix, cast_intMatrixWordProduct, List.map_map]
  rfl

theorem block_nonsingular (w : Block) : (blockMatrix w).Nonsingular := by
  have inv : (matrixWordProduct (w.map interpret)).Nonsingular := by
    refine matrixWordProduct_nonsingular (alphabet := w.map interpret) ?_ (fun _ h => h)
    intro m hm
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
    exact t.matrix_nonsingular (by decide : 0 < codingPrime)
  intro hz
  apply inv
  rw [← block_cast, ← IntMatrix2.cast_det]
  exact_mod_cast hz

variable {α : Type}

theorem blocks_nonsingular (letters : List α) (word : α → Block) :
    ∀ m ∈ letters.map (blockMatrix ∘ word), m.Nonsingular := by
  intro m hm
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
  exact block_nonsingular _

theorem flat_product (word : α → Block) (xs : List α) :
    matrixWordProduct (xs.map fun a => (blockMatrix (word a)).cast) =
      matrixWordProduct ((xs.flatMap word).map interpret) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, matrixWordProduct_cons, List.flatMap_cons, List.map_append,
      matrixWordProduct_append]
    exact congrArg₂ _ ih (block_cast _)

/-- Use any representative for a shared block. The converse sees every matrix word. -/
theorem blocks_reachable (letters : List α) (word : α → Block) (valid : α → Prop)
    (sound : ∀ a ∈ letters, valid a)
    (complete : ∀ a, valid a → ∃ b ∈ letters, word b = word a) (s t : Vec2) :
    ProjectivelyReachable ((letters.map (blockMatrix ∘ word)).map IntMatrix2.cast) s t ↔
      ∃ xs : List α, (∀ a ∈ xs, valid a) ∧
        SameLine (physicalWordAction codingPrime (xs.flatMap word) s) t := by
  constructor
  · rintro ⟨w, over, act⟩
    obtain ⟨xs, ok, rfl⟩ := lift_word over
    refine ⟨xs, fun a ha => sound a (ok a ha), ?_⟩
    simp only [Function.comp_apply] at act
    rw [flat_product] at act
    rw [physicalWordAction_eq_product]
    exact act
  · rintro ⟨xs, ok, act⟩
    refine ⟨xs.map (fun a => (blockMatrix (word a)).cast), ?_, ?_⟩
    · intro m hm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      obtain ⟨b, hb, eq⟩ := complete a (ok a ha)
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨b, hb, congrArg blockMatrix eq⟩, rfl⟩
    · rw [flat_product]
      exact physicalWordAction_eq_product codingPrime (xs.flatMap word) s ▸ act

end Planar
