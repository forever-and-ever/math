import Mathlib.Computability.NFA
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.Option

/-!
# Word labels on a finite graph

One transition may read a whole nonempty word. The intermediate
states remember only a destination and a suffix of one label.
-/

namespace Planar.Relay

variable {σ ι : Type}

private theorem derivatives [Finite σ] (L : σ → Language Bool)
    (step : ∀ s a, ∃ T : Set σ, ∀ w, a :: w ∈ L s ↔ ∃ t ∈ T, w ∈ L t)
    (start : σ) : (L start).IsRegular := by
  classical
  choose move rule using step
  let m : DFA Bool (Set σ) := {
    start := {start}
    step := fun S a => {t | ∃ s ∈ S, t ∈ move s a}
    accept := {S | ∃ s ∈ S, [] ∈ L s} }
  have agree (S : Set σ) (w : List Bool) :
      m.evalFrom S w ∈ m.accept ↔ ∃ s ∈ S, w ∈ L s := by
    induction w generalizing S with
    | nil => rfl
    | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      constructor
      · rintro ⟨t, ⟨s, mem, edge⟩, tail⟩
        exact ⟨s, mem, (rule s a w).mpr ⟨t, edge, tail⟩⟩
      · rintro ⟨s, mem, hit⟩
        obtain ⟨t, edge, tail⟩ := (rule s a w).mp hit
        exact ⟨t, ⟨s, mem, edge⟩, tail⟩
  refine ⟨_, Fintype.ofFinite (Set σ), m, ?_⟩
  ext w
  rw [DFA.mem_accepts]
  exact (agree {start} w).trans (by simp)

private abbrev Remainder (spell : ι → List Bool) :=
  Option ((i : ι) × Fin ((spell i).length+1))

private def rest (spell : ι → List Bool) : Remainder spell → List Bool
  | none => []
  | some ⟨i, n⟩ => (spell i).drop n.val

private theorem drop (spell : ι → List Bool) (i : ι) {n : Nat} {a : Bool} {v : List Bool}
    (eq : (spell i).drop n = a :: v) : ∃ r, rest spell r = v := by
  have ne : (spell i).drop n ≠ [] := by rw [eq]; simp
  have high := Nat.lt_of_not_ge (fun h => ne (List.drop_eq_nil_of_le h))
  exact ⟨some ⟨i, ⟨n+1, Nat.succ_lt_succ high⟩⟩, by
    rw [rest]
    change (spell i).drop (n+1) = _
    rw [← List.tail_drop, eq]
    rfl⟩

/-- A finite system of right-linear language equations with nonempty
transition labels accepts a regular language at every start state. -/
theorem regular [Finite σ] [Finite ι] (L : σ → Language Bool)
    (spell : ι → List Bool) (ne : ∀ i, spell i ≠ [])
    (edge : σ → ι → σ → Prop)
    (rule : ∀ s a w, a :: w ∈ L s ↔
      ∃ i t u, edge s i t ∧ a :: w = spell i ++ u ∧ u ∈ L t)
    (start : σ) : (L start).IsRegular := by
  let read : σ × Remainder spell → Language Bool :=
    fun p => {w | ∃ u, w = rest spell p.2 ++ u ∧ u ∈ L p.1}
  have equiv (s : σ) : read (s, none) = L s := by
    ext w
    change (∃ u, w = [] ++ u ∧ u ∈ L s) ↔ _
    simp
  rw [← equiv]
  refine derivatives read ?_ (start, none)
  rintro ⟨s, r⟩ a
  cases eq : rest spell r with
  | nil =>
    refine ⟨{p | ∃ i, edge s i p.1 ∧ spell i = a :: rest spell p.2}, ?_⟩
    intro w
    change (∃ u, a :: w = rest spell r ++ u ∧ u ∈ L s) ↔ _
    rw [eq]
    simp only [List.nil_append, exists_eq_left', rule]
    constructor
    · rintro ⟨i, t, u, hit, line, tail⟩
      cases out : spell i with
      | nil => exact (ne i out).elim
      | cons b v =>
        rw [out, List.cons_append] at line
        obtain ⟨rfl, rfl⟩ := List.cons.inj line
        obtain ⟨z, same⟩ := drop spell i (n := 0) (by simpa using out)
        exact ⟨(t, z), ⟨i, hit, by rw [out, same]⟩, u, by rw [same], tail⟩
    · rintro ⟨⟨t, z⟩, ⟨i, hit, line⟩, u, rfl, tail⟩
      exact ⟨i, t, u, hit, by rw [line]; rfl, tail⟩
  | cons b v =>
    obtain ⟨z, same⟩ : ∃ z, rest spell z = v := by
      cases r with
      | none => contradiction
      | some i => exact drop spell i.1 (n := i.2.val) eq
    refine ⟨{p | a = b ∧ p = (s, z)}, ?_⟩
    intro w
    constructor
    · rintro ⟨u, line, tail⟩
      change a :: w = rest spell r ++ u at line
      rw [eq, List.cons_append] at line
      obtain ⟨rfl, rfl⟩ := List.cons.inj line
      exact ⟨(s, z), ⟨rfl, rfl⟩, u, by rw [same], tail⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, u, line, tail⟩
      exact ⟨u, by rw [eq, List.cons_append, line, same], tail⟩

end Planar.Relay
