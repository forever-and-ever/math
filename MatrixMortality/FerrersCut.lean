import MatrixMortality.Ferrers
import Mathlib.Tactic.Linarith

/-!
# Cuts of weighted diagrams

The two bounds are P (width plus one) and Q (height). The value
is twice the weighted area minus one. These rules build a diagram
from either exposed edge; they do not assume a greedy reading.
-/

namespace MatrixMortality.Ferrers

variable {P Q n r m : ℕ} {ds : List ℕ}

/-- Rectangle with zero rows added at the bottom to fill its height. -/
def Ink (P Q n : ℕ) : Prop :=
  1 ≤ P ∧ ∃ ds, Fits (P-1) ds ∧ ds.length = Q ∧ n+1 = 2*mass 2 3 ds

private theorem widen {i j : ℕ} (inc : i ≤ j) (h : Fits i ds) : Fits j ds := by
  cases ds with
  | nil => trivial
  | cons _ _ => exact ⟨h.1.trans inc, h.2⟩

private theorem pad {i : ℕ} (h : Fits i ds) :
    Fits i (ds ++ [0]) ∧ mass 2 3 (ds ++ [0]) = mass 2 3 ds := by
  induction ds generalizing i with
  | nil => simp [Fits, mass, bar]
  | cons d ds ih =>
    obtain ⟨shape, eq⟩ := ih h.2
    exact ⟨⟨h.1, shape⟩, by simp only [List.cons_append, mass, eq]⟩

/-- A diagram still fits after expanding its bounding rectangle. -/
theorem Ink.relax {p q : ℕ} (h : Ink p q n) (w : p ≤ P) (t : q ≤ Q) : Ink P Q n := by
  induction t with
  | refl =>
    obtain ⟨pos, ds, fit, size, weight⟩ := h
    exact ⟨pos.trans w, ds, widen (Nat.sub_le_sub_right w 1) fit, size, weight⟩
  | step _ ih =>
    obtain ⟨pos, ds, fit, size, weight⟩ := ih
    obtain ⟨shape, same⟩ := pad fit
    exact ⟨pos, ds ++ [0], shape, by simp [size], by rw [same, weight]⟩

/-- Put back a top row of length r−1. -/
theorem Ink.row (h : Ink r Q m) (le : r ≤ P) (sum : n = 2^r+3*m) :
    Ink P (Q+1) n := by
  obtain ⟨pos, ds, fit, size, weight⟩ := h
  have barSize : bar 2 (r-1) + 1 = 2^(r-1) := by
    simpa using rim (by decide : 0 < 2) (r-1)
  have power : 2^r = 2^(r-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel pos]
  refine ⟨pos.trans le, (r-1)::ds, ⟨Nat.sub_le_sub_right le 1, fit⟩, by simp [size], ?_⟩
  rw [mass, sum, power, ← barSize]
  omega

private theorem lift {i : ℕ} (h : Fits i ds) :
    Fits (i+1) (ds.map Nat.succ) ∧
      2*mass 2 3 (ds.map Nat.succ) + 1 = 3^ds.length + 4*mass 2 3 ds := by
  induction ds generalizing i with
  | nil => simp [Fits, mass]
  | cons d ds ih =>
    obtain ⟨shape, eq⟩ := ih h.2
    refine ⟨⟨Nat.succ_le_succ h.1, shape⟩, ?_⟩
    rw [List.map_cons, mass, mass, bar, List.length_cons, pow_succ]
    omega

/-- Put back a first column of height r, then pad to height Q. -/
theorem Ink.column (h : Ink P r m) (le : r ≤ Q) (sum : n = 3^r+2*m) :
    Ink (P+1) Q n := by
  obtain ⟨pos, ds, fit, size, weight⟩ := h
  obtain ⟨shape, eq⟩ := lift fit
  have raised : Ink (P+1) r n := by
    refine ⟨Nat.succ_pos _, ds.map Nat.succ, ?_, by simp [size], ?_⟩
    · rwa [Nat.sub_add_cancel pos] at shape
    · rw [size] at eq
      omega
  exact raised.relax le_rfl le

/-- Place the rectangle between the two endpoints of a loosened walk. -/
theorem Ink.connect {i j x y : ℕ} (h : Ink P Q n) (width : P ≤ i+1) (height : Q ≤ j)
    (balance : 2^(i+1)*x = n + 3^j*(2*y+1)) : Walk 2 3 1 y i j x := by
  obtain ⟨_, ds, fit, size, weight⟩ := h.relax width height
  exact loosened.mpr ⟨ds, fit, size, by omega⟩

end MatrixMortality.Ferrers
