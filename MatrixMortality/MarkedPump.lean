import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Finite.Lattice

/-!
# Pumping a marked successful word

At a repeated grammar symbol the outer context contributes one
word on each side. Pumping produces three points on which two
maps agree. For projectivities three distinct points suffice.
-/

namespace MatrixMortality.MarkedPump

variable {X : Type*} {u v w : X → X} {z : X}

/-- Four pumps at one input force a sandwich identity if the first
three iterates are distinct and detect equality of the two maps. -/
theorem force (vinj : Function.Injective v)
    (one : v (w (u z)) = w z)
    (two : v (v (w (u (u z)))) = w z)
    (three : v (v (v (w (u (u (u z)))))) = w z)
    (detect : ∀ x y t : X, x ≠ y → y ≠ t → x ≠ t →
      v (w (u x)) = w x → v (w (u y)) = w y → v (w (u t)) = w t →
      ∀ s, v (w (u s)) = w s)
    (distinct : z ≠ u z ∧ u z ≠ u (u z) ∧ z ≠ u (u z)) :
    ∀ s, v (w (u s)) = w s := by
  have next : v (w (u (u z))) = w (u z) := vinj (two.trans one.symm)
  have third : v (w (u (u (u z)))) = w (u (u z)) := vinj (vinj (three.trans two.symm))
  exact detect z (u z) (u (u z)) distinct.1 distinct.2.1 distinct.2.2 one next third

variable {A : Type*} {move : X → A → X} {x y : X}

/-- Words in time order that give the desired hit. -/
def hits (move : X → A → X) (x y : X) : Language A :=
  {w | w.foldl move x = y}

/-- All intermediate points, including the ends, on the specified words. -/
def trace (move : X → A → X) (x : X) (L : Language A) : Set X :=
  {t | ∃ u v : List A, u ++ v ∈ L ∧ u.foldl move x = t}

private theorem inject (letters : ∀ a, Function.Injective fun s => move s a) (w : List A) :
    Function.Injective fun s => w.foldl move s := by
  induction w with
  | nil => exact Function.injective_id
  | cons a t ih => exact ih.comp (letters a)

/-- Every regular sublanguage supported on hits travels through
only finitely many points, even if the full language is larger. -/
theorem finite_trace {L : Language A}
    (letters : ∀ a, Function.Injective fun s => move s a)
    (sound : ∀ {w : List A}, w ∈ L → w ∈ hits move x y) (reg : L.IsRegular) :
    (trace move x L).Finite := by
  let states (q : Language A) : Set X :=
    {s | (∃ v, v ∈ q) ∧ ∀ w ∈ q, w.foldl move s = y}
  have small (q : Language A) : (states q).Finite := by
    refine Set.Subsingleton.finite ?_
    intro s hs t ht
    obtain ⟨w, hw⟩ := hs.1
    exact inject letters w ((hs.2 w hw).trans (ht.2 w hw).symm)
  have bound := reg.finite_range_leftQuotient.biUnion (t := states) (fun q _ => small q)
  refine bound.subset ?_
  rintro _ ⟨u, v, good, rfl⟩
  refine Set.mem_biUnion (Set.mem_range_self u) ⟨⟨v, good⟩, ?_⟩
  intro w hw
  have target : (u ++ w).foldl move x = y := sound (w := u ++ w) hw
  exact List.foldl_append.symm.trans target

/-- The converse for the full language uses each point as a
state, with the empty quotient for prefixes that cannot finish. -/
theorem regular (letters : ∀ a, Function.Injective fun s => move s a) :
    (hits move x y).IsRegular ↔ (trace move x (hits move x y)).Finite := by
  refine ⟨finite_trace letters (fun h => h), fun finite => ?_⟩
  let L := hits move x y
  have inventory := (finite.image (fun s => hits move s y)).insert (0 : Language A)
  refine Language.IsRegular.of_finite_range_leftQuotient (inventory.subset ?_)
  rintro _ ⟨u, rfl⟩
  by_cases good : ∃ v : List A, u ++ v ∈ L
  · obtain ⟨v, hv⟩ := good
    refine Set.mem_insert_of_mem _ ⟨u.foldl move x, ⟨u, v, hv, rfl⟩, ?_⟩
    ext w
    change w.foldl move (u.foldl move x) = y ↔ (u ++ w).foldl move x = y
    rw [List.foldl_append]
  · left
    ext w
    exact iff_of_false (fun h => good ⟨w, h⟩) (fun h => h)

end MatrixMortality.MarkedPump
