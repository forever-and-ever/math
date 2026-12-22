import Mathlib.Algebra.Group.Defs
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Rat.Cast.Order

/-!
# Comparing two ordered lists of marks

After equal locations are combined and zero sums omitted, a comparison
needs the two origins only for the first pair of marks. Every subsequent
comparison is between displacements from the preceding pair.
-/

namespace MatrixMortality.MarkRows

variable {G : Type*} [AddCommGroup G] [LinearOrder G]

/-- Each pair gives the displacement to the next mark and its charge. -/
def place (x : G) : List (G × ℚ) → List (G × ℚ)
  | [] => []
  | (d, c) :: l => (x+d, c) :: place (x+d) l

/-- Coefficient of a given position. -/
def charge (x : G) : List (G × ℚ) → ℚ
  | [] => 0
  | (p, c) :: l => (if p = x then c else 0) + charge x l

/-- Absolute positions in strictly increasing order, without zero charges. -/
def Clean (l : List (G × ℚ)) : Prop :=
  l.Pairwise (fun a b => a.1 < b.1) ∧ ∀ a ∈ l, a.2 ≠ 0

variable {x y p q : G} {c b : ℚ} {u v : List (G × ℚ)}

omit [AddCommGroup G] in
private theorem before (early : ∀ a ∈ u, x < a.1) : charge x u = 0 := by
  induction u with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨p, b⟩ := a
    have lt : x < p := early _ List.mem_cons_self
    rw [charge, if_neg lt.ne', ih (fun i h => early i (List.mem_cons_of_mem _ h)), zero_add]

omit [AddCommGroup G] in
private theorem Clean.drop (h : Clean ((p, c) :: u)) : Clean u :=
  ⟨(List.pairwise_cons.mp h.1).2, fun a ha => h.2 a (List.mem_cons_of_mem _ ha)⟩

omit [AddCommGroup G] in
private theorem Clean.head (h : Clean ((p, c) :: u)) :
    charge p ((p, c) :: u) = c ∧ c ≠ 0 := by
  have zero : charge p u = 0 := before (List.pairwise_cons.mp h.1).1
  exact ⟨by rw [charge, if_pos rfl, zero, add_zero], h.2 _ List.mem_cons_self⟩

omit [AddCommGroup G] in
private theorem Clean.first (h : Clean ((p, c) :: u)) (k : Clean ((q, b) :: v))
    (eq : ∀ t, charge t ((p, c) :: u) = charge t ((q, b) :: v)) : q ≤ p := by
  by_contra! lt
  have zero : charge p ((q, b) :: v) = 0 := by
    refine before ?_
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact lt
    · exact lt.trans ((List.pairwise_cons.mp k.1).1 a tail)
  exact h.head.2 (h.head.1.symm.trans ((eq p).trans zero))

omit [AddCommGroup G] in
private theorem identical (h : Clean u) (k : Clean v)
    (eq : ∀ t, charge t u = charge t v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons a l =>
      obtain ⟨q, b⟩ := a
      exact (k.head.2 (k.head.1.symm.trans (eq q).symm)).elim
  | cons a l ih =>
    obtain ⟨p, c⟩ := a
    cases v with
    | nil => exact (h.head.2 (h.head.1.symm.trans (eq p))).elim
    | cons a r =>
      obtain ⟨q, b⟩ := a
      have loc := le_antisymm (k.first h fun t => (eq t).symm) (h.first k eq)
      subst q
      have same := h.head.1.symm.trans ((eq p).trans k.head.1)
      subst b
      have rest : l = r := by
        refine ih h.drop k.drop fun t => ?_
        have split := eq t
        rw [charge, charge] at split
        exact add_left_cancel split
      rw [rest]

omit [LinearOrder G] in
private theorem recover (eq : place x u = place x v) : u = v := by
  induction u generalizing x v with
  | nil =>
    cases v with
    | nil => rfl
    | cons a _ => cases a; cases eq
  | cons a l ih =>
    obtain ⟨p, c⟩ := a
    cases v with
    | nil => cases eq
    | cons a r =>
      obtain ⟨q, b⟩ := a
      obtain ⟨head, tail⟩ := List.cons.inj eq
      obtain ⟨shift, mark⟩ := Prod.mk.inj head
      have dist := add_left_cancel shift
      subst q
      rw [mark, ih tail]

/-- Negate the charges on the second walk before comparison. -/
theorem match_iff (h : Clean (place x u)) (k : Clean (place y v)) :
    (∀ t, charge t (place x u) = charge t (place y v)) ↔
      (u = [] ∧ v = []) ∨ ∃ p q c l, u = (p, c) :: l ∧ v = (q, c) :: l ∧ x+p = y+q := by
  constructor
  · intro eq
    have same := identical h k eq
    cases u with
    | nil =>
      cases v with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons a _ => cases a; cases same
    | cons a l =>
      obtain ⟨p, c⟩ := a
      cases v with
      | nil => cases same
      | cons a r =>
        obtain ⟨q, b⟩ := a
        obtain ⟨head, tail⟩ := List.cons.inj same
        obtain ⟨loc, mark⟩ := Prod.mk.inj head
        have rest : l = r := recover (by rw [loc] at tail; exact tail)
        exact .inr ⟨p, q, c, l, rfl, by rw [rest, mark], loc⟩
  · rintro (⟨rfl, rfl⟩ | ⟨p, q, c, l, rfl, rfl, loc⟩) t
    · rfl
    · rw [place, place, loc]

end MatrixMortality.MarkRows
