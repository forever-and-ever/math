import Planar.RelayPrune

/-!
# Primitive recursion on the finite controls
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

/-- Encoding by any fixed enumeration of a finite set. -/
abbrev finiteCode (A : Type) [Finite A] : Primcodable A :=
  letI := Fintype.ofFinite A
  Primcodable.ofEquiv _ (Fintype.equivFin A)

/-- Only seated cursors appear in the clipped tables. -/
scoped instance seat : Primcodable Seat := finiteCode Seat

/-- All three kinds of stroke. -/
instance : Finite ReturnHinge.Stroke := by
  letI := Fintype.ofList [ReturnHinge.Stroke.fire,.dark,.bright]
    (fun s => by cases s <;> simp)
  infer_instance

/-- The packet alphabet for a paid word. -/
scoped instance stroke : Primcodable ReturnHinge.Stroke := finiteCode _

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem table [Finite β] (P : β → Prop) : PrimrecPred P :=
  Primrec.primrecPred (dom_finite _)

theorem test_table [Finite β] {f : α → β} (p : Primrec f) (P : β → Prop) :
    PrimrecPred fun x => P (f x) := (table P).comp p

theorem finite_observation [Finite β] {f : α → β} (p : Primrec f) {P : α → Prop}
    (same : ∀ x y, f x = f y → (P x ↔ P y)) : PrimrecPred P := by
  have test := test_table p (fun b => ∃ x, f x = b ∧ P x)
  exact test.of_eq fun y => ⟨fun ⟨x,e,h⟩ => (same _ _ e).mp h,fun h => ⟨y,rfl,h⟩⟩

theorem fixed_cases {δ : Type} {P : α → δ → Prop} (s : Finset δ)
    (h : ∀ d, Attested fun x => P x d) :
    Attested fun x => ∀ d ∈ s, P x d := by
  induction s using Finset.induction_on with
  | empty =>
    exact (Attested.check (Primrec.eq.comp (const 0) (const (0:ℕ)))).iff fun x => by simp
  | @insert d s _ ih =>
    exact ((h d).and ih).iff fun x => (Finset.forall_mem_insert d s (P x)).symm

theorem alternatives {δ : Type} {P : α → δ → Prop} (s : Finset δ)
    (h : ∀ d, Attested fun x => P x d) :
    Attested fun x => ∃ d ∈ s, P x d := by
  induction s using Finset.induction_on with
  | empty =>
    exact (Attested.check (Primrec.eq.comp (const 0) (const (1:ℕ)))).iff fun x => by simp
  | @insert d s _ ih =>
    exact ((h d).or ih).iff fun x => by simp

end Search

end

end Planar.Relay
