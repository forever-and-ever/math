import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Reading a multiplier from two failed addresses

A block reader gets one exception when it misses a second gain.
Two failed addresses for the same parameter differ by a known
unit times that parameter. Their ordinary digits therefore encode
the parameter, without recording the witness to failure.
-/

namespace MatrixMortality.SingleDrop

open Finset

variable {α β : Type*} {t n : ℕ}

/-- Count a family by an injective record of t successive blocks,
all drawn from S except at one unspecified position. -/
theorem oneException [Fintype α] (B : Finset β) (S : Finset α) (seed : S.Nonempty)
    (read : β → Fin t → α) (inj : Set.InjOn read B)
    (law : ∀ b ∈ B, ∃ j, ∀ i, i ≠ j → read b i ∈ S) :
    B.card ≤ t * Fintype.card α * S.card ^ t := by
  classical
  obtain ⟨s,hs⟩ := seed
  let unpack (v : (Fin t × α) × (Fin t → ↥S)) (i : Fin t) :=
    if i = v.1.1 then v.1.2 else (v.2 i).val
  have cover : B.image read ⊆ univ.image unpack := by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    obtain ⟨j,hj⟩ := law b hb
    let slots (i : Fin t) : ↥S := if h : i = j then ⟨s,hs⟩ else ⟨read b i,hj i h⟩
    refine mem_image.mpr ⟨((j,read b j), slots), mem_univ _, ?_⟩
    funext i
    by_cases eq : i = j
    · simp [unpack, eq]
    · simp [unpack, slots, eq]
  have bound := (card_le_card cover).trans card_image_le
  simpa only [card_image_of_injOn inj, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_coe] using bound

/-- Both observations use a common alphabet. Their difference
is independent of the input chosen to witness each failure. -/
theorem recover (bad : Finset (ZMod n)) (S : Finset α)
    (digits : ZMod n → Fin t → α) (inj : Function.Injective digits)
    (z : ZMod n → ZMod n) {c : ZMod n} (unit : IsUnit c)
    (first : ∀ u ∈ bad, ∀ i, digits (1 + u*z u) i ∈ S)
    (second : ∀ u ∈ bad, ∀ i, digits (1 + u*(z u-c)) i ∈ S) :
    bad.card ≤ (S.card^t)^2 := by
  classical
  let left (u : ↥bad) (i : Fin t) : ↥S :=
    ⟨digits (1 + u.val*z u.val) i, first u.val u.property i⟩
  let right (u : ↥bad) (i : Fin t) : ↥S :=
    ⟨digits (1 + u.val*(z u.val-c)) i, second u.val u.property i⟩
  let record (u : ↥bad) := (left u, right u)
  have unique : Function.Injective record := by
    intro u v eq
    have l : 1 + u.val*z u.val = 1 + v.val*z v.val :=
      inj (funext fun i => congrArg (fun p => (p.1 i).val) eq)
    have r : 1 + u.val*(z u.val-c) = 1 + v.val*(z v.val-c) :=
      inj (funext fun i => congrArg (fun p => (p.2 i).val) eq)
    refine Subtype.ext (unit.mul_right_cancel ?_)
    linear_combination l - r
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq]
    using Fintype.card_le_of_injective record unique

/-- Entropy budget at a separating cut. A is the prefix entropy,
C the tail entropy conditional on that prefix, X and Y the two
unconditional tail entropies. The second reading pays error E. -/
theorem budget {A C X Y m n f E L r : ℝ} (hr : 0 ≤ r)
    (head : A ≤ m*f) (first : X ≤ n*f) (second : Y ≤ n*f + E)
    (shift : r*(A+C-X-L) ≤ X+Y-2*C) :
    (2+r)*((m+n)*f-(A+C)) ≥ r*(m*f-L)-E := by
  linear_combination 2*head + first + r*first + second + shift

end MatrixMortality.SingleDrop
