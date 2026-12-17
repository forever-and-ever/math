import Planar.RelayClue

/-!
# Ranked finite derivations cannot certify circular reads
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

/-- An inferential height and the conclusion at that height. -/
abbrev ProofList := List (ℕ × Beam)

/-- Only a pause or a conclusion of strictly smaller height. -/
def Prior (leave : Beam → Prop) (l : ProofList) (n : ℕ) (x : Beam) :=
  leave x ∨ ∃ e ∈ l, e.1 < n ∧ e.2 = x

/-- Every entry is justified by a non-stop rule. -/
def Closed (m : Rig) (leave gate : Beam → Prop) (l : ProofList) :=
  ∀ e ∈ l, Clue m (Prior leave l e.1) gate e.2

/-- A strict root must actually be derived. Only its descendants
may discharge an obligation by a pause. -/
def Derived (m : Rig) (leave gate : Beam → Prop) (strict : Bool) (x : Beam) :=
  ∃ l : ProofList, Closed m leave gate l ∧
    ((strict = false ∧ leave x) ∨ ∃ e ∈ l, e.2 = x)

variable {m : Rig} {leave gate : Beam → Prop} {l r : ProofList}
  {n i : ℕ} {strict : Bool} {x : Beam}

theorem Prior.weaken (p : Prior leave l n x) (more : l ⊆ r) (le : n ≤ i) :
    Prior leave r i x := by
  rcases p with h | ⟨e,mem,lt,eq⟩
  · exact .inl h
  · exact .inr ⟨e,more mem,lt.trans_le le,eq⟩

theorem Closed.append (a : Closed m leave gate l) (b : Closed m leave gate r) :
    Closed m leave gate (l++r) := by
  intro e mem
  rcases List.mem_append.mp mem with hit|hit
  · exact (a _ hit).map fun _ prev => prev.weaken (List.subset_append_left ..) le_rfl
  · exact (b _ hit).map fun _ prev => prev.weaken (List.subset_append_right ..) le_rfl

theorem Closed.establish (h : Closed m leave gate l) (step : Clue m (Prior leave l n) gate x) :
    Derived m leave gate strict x := by
  have sub : l ⊆ (n,x)::l := List.subset_cons_of_subset _ (List.Subset.refl _)
  refine ⟨(n,x)::l,?_,.inr ⟨_,List.mem_cons_self,rfl⟩⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl|hit
  · exact step.map fun _ prev => prev.weaken sub le_rfl
  · exact (h _ hit).map fun _ prev => prev.weaken sub le_rfl

theorem Closed.sound (h : Closed m leave gate l) (mem : (n,x) ∈ l) :
    Panel m leave gate strict x := by
  induction n using Nat.strong_induction_on generalizing strict x with
  | h n ih =>
    refine (h _ mem).sound ?_
    intro y prev
    rcases prev with pause|⟨⟨k,b⟩,hit,lt,rfl⟩
    · exact .stop pause
    · exact ih k lt hit

theorem Derived.sound (h : Derived m leave gate strict x) :
    Panel m leave gate strict x := by
  obtain ⟨l,valid,⟨rfl,pause⟩|⟨⟨n,b⟩,mem,rfl⟩⟩ := h
  · exact .stop pause
  · exact valid.sound mem

end Search

end

end Planar.Relay
