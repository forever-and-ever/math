import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Degrees along paths through two rows

Clear the negative powers in a one-variable specialization by multiplying
each layer by a common monomial. Nonzero entries in a column have equal
degree. A switch from either row to the other is optional; neither diagonal
entry may vanish. If no nonempty interval balances the two column degrees,
every path gives a lower bound for the degree of its product entry.
-/

namespace MatrixMortality.ClockPath

open Polynomial
open scoped Matrix Polynomial

noncomputable section

/-- A polynomial matrix with two column degrees and both diagonal entries present. -/
structure Layer (K : Type) [CommRing K] where
  /-- The acting polynomial matrix. -/
  mat : Matrix (Fin 2) (Fin 2) K[X]
  /-- Degree paid when the path enters through a given column. -/
  level : Fin 2 → ℕ
  stay (i : Fin 2) : mat i i ≠ 0
  grade (i j : Fin 2) : mat i j ≠ 0 → (mat i j).natDegree = level j

variable {K : Type} [CommRing K]

/-- Degree gained by staying in the first row rather than the second. -/
def tilt (m : Layer K) : ℤ := (m.level 0 : ℤ) - m.level 1

/-- No nonempty initial interval brings the given degree difference to zero. -/
def Apart (d : ℤ) (l : List (Layer K)) : Prop :=
  ∀ a b, l = a ++ b → a ≠ [] → d + (a.map tilt).sum ≠ 0

/-- No nonempty interval has equal total degree on the two diagonals. -/
def Clear (l : List (Layer K)) : Prop := ∀ a b, l = a ++ b → Apart 0 b

/-- Matrices listed in order of action on a column. -/
def strike : List (Layer K) → Matrix (Fin 2) (Fin 2) K[X]
  | [] => 1
  | m :: l => strike l * m.mat

/-- A nonvanishing path, with the sum of its individual degrees. -/
inductive Path : List (Layer K) → Fin 2 → Fin 2 → ℕ → Prop
  | nil (i) : Path [] i i 0
  | cons {m : Layer K} {l i j k d} :
      m.mat j i ≠ 0 → Path l j k d → Path (m :: l) i k (m.level i + d)

variable {m : Layer K} {l : List (Layer K)} {d : ℤ}

private theorem Apart.head (h : Apart d (m :: l)) : d + tilt m ≠ 0 := by
  simpa using h [m] l rfl (List.cons_ne_nil _ _)

private theorem Apart.tail (h : Apart d (m :: l)) : Apart (d + tilt m) l := by
  intro a b eq _
  simpa only [List.map_cons, List.sum_cons, add_assoc] using
    h (m :: a) b (by rw [eq, List.cons_append]) (List.cons_ne_nil _ _)

private theorem Clear.tail (h : Clear (m :: l)) : Clear l :=
  fun a b eq => h (m :: a) b (by rw [eq, List.cons_append])

private theorem Clear.start (h : Clear l) : Apart 0 l := h [] l rfl

private def Ready (v : Fin 2 → K[X]) (l : List (Layer K)) : Prop :=
  v 0 ≠ 0 → v 1 ≠ 0 → Apart ((v 0).natDegree - (v 1).natDegree : ℤ) l

private def bill (m : Layer K) (v : Fin 2 → K[X]) (i : Fin 2) : ℕ :=
  m.level i + (v i).natDegree

variable {v : Fin 2 → K[X]}

private theorem unequal (h : Ready v (m :: l)) (x : v 0 ≠ 0) (y : v 1 ≠ 0) :
    bill m v 0 ≠ bill m v 1 := by
  have t := (h x y).head
  unfold tilt at t
  unfold bill
  omega

private theorem add_bound {x y : K[X]} (live : x ≠ 0)
    (split : y ≠ 0 → x.natDegree ≠ y.natDegree) :
    x+y ≠ 0 ∧ x.natDegree ≤ (x+y).natDegree ∧
      ((x+y).natDegree = x.natDegree ∨ y ≠ 0 ∧ (x+y).natDegree = y.natDegree) := by
  by_cases hy : y = 0
  · simp [hy, live]
  rcases lt_or_gt_of_ne (split hy) with lt|gt
  · have eq := natDegree_add_eq_right_of_natDegree_lt lt
    exact ⟨fun e => by rw [e, natDegree_zero] at eq; omega, lt.le.trans eq.ge,
      .inr ⟨hy,eq⟩⟩
  · have eq := natDegree_add_eq_left_of_natDegree_lt gt
    exact ⟨fun e => by rw [e, natDegree_zero] at eq; omega, eq.ge, .inl eq⟩

variable [IsDomain K]

private theorem edge (h : Ready v (m :: l)) {i j : Fin 2}
    (enter : v i ≠ 0) (cross : m.mat j i ≠ 0) :
    (m.mat *ᵥ v) j ≠ 0 ∧ bill m v i ≤ ((m.mat *ᵥ v) j).natDegree ∧
      (v 0 ≠ 0 ∧ ((m.mat *ᵥ v) j).natDegree = bill m v 0 ∨
       v 1 ≠ 0 ∧ ((m.mat *ᵥ v) j).natDegree = bill m v 1) := by
  have cost (k : Fin 2) (a : m.mat j k ≠ 0) (b : v k ≠ 0) :
      (m.mat j k * v k).natDegree = bill m v k := by
    rw [natDegree_mul a b, m.grade j k a, bill]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · obtain ⟨nz,lo,g⟩ := add_bound (y := m.mat j 1 * v 1) (mul_ne_zero cross enter) (fun ne => by
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
      rw [cost 0 cross enter, cost 1 a b]
      exact unequal h enter b)
    rw [cost 0 cross enter] at lo g
    refine ⟨nz,lo,?_⟩
    rcases g with e|⟨ne,e⟩
    · exact .inl ⟨enter,e⟩
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
    exact .inr ⟨b,e.trans (cost 1 a b)⟩
  · rw [add_comm]
    obtain ⟨nz,lo,g⟩ := add_bound (y := m.mat j 0 * v 0) (mul_ne_zero cross enter) (fun ne => by
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
      rw [cost 1 cross enter, cost 0 a b]
      exact (unequal h b enter).symm)
    rw [cost 1 cross enter] at lo g
    refine ⟨nz,lo,?_⟩
    rcases g with e|⟨ne,e⟩
    · exact .inr ⟨enter,e⟩
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ne
    exact .inl ⟨b,e.trans (cost 0 a b)⟩

private theorem next (h : Ready v (m :: l)) (clear : Clear (m :: l)) :
    Ready (m.mat *ᵥ v) l := by
  intro x y
  by_cases a : v 0 = 0
  · have b : v 1 ≠ 0 := fun z => x (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a,z])
    obtain ⟨_,_,g⟩ := edge h b (m.stay 1)
    have c : m.mat 0 1 ≠ 0 :=
      fun z => x (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a,z])
    obtain ⟨_,_,k⟩ := edge h b c
    have eq := ((k.resolve_left (fun z => z.1 a)).2).trans
      (g.resolve_left (fun z => z.1 a)).2.symm
    rw [eq, sub_self]
    exact clear.tail.start
  by_cases b : v 1 = 0
  · have c : m.mat 1 0 ≠ 0 :=
      fun z => y (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b,z])
    have g := (edge h a (m.stay 0)).2.2.resolve_right (fun z => z.1 b)
    have k := (edge h a c).2.2.resolve_right (fun z => z.1 b)
    rw [g.2, k.2, sub_self]
    exact clear.tail.start
  obtain ⟨_,lo,g⟩ := edge h a (m.stay 0)
  obtain ⟨_,hi,k⟩ := edge h b (m.stay 1)
  have cases : ((m.mat *ᵥ v) 0).natDegree = ((m.mat *ᵥ v) 1).natDegree ∨
      ((m.mat *ᵥ v) 0).natDegree = bill m v 0 ∧
      ((m.mat *ᵥ v) 1).natDegree = bill m v 1 := by
    have ne := unequal h a b
    rcases g with ⟨_,g⟩|⟨_,g⟩ <;> rcases k with ⟨_,k⟩|⟨_,k⟩ <;> omega
  rcases cases with eq|⟨top,bot⟩
  · rw [eq, sub_self]
    exact clear.tail.start
  · rw [top, bot, show (bill m v 0 - bill m v 1 : ℤ) =
        (v 0).natDegree - (v 1).natDegree + tilt m by unfold bill tilt; omega]
    exact (h a b).tail

private theorem path_bound {i j : Fin 2} {w : ℕ} (p : Path l i j w)
    (clear : Clear l) (h : Ready v l) (live : v i ≠ 0) :
    (strike l *ᵥ v) j ≠ 0 ∧ w + (v i).natDegree ≤ ((strike l *ᵥ v) j).natDegree := by
  induction p generalizing v with
  | nil => simp [strike, live]
  | cons cross rest ih =>
    rw [strike, ← Matrix.mulVec_mulVec]
    obtain ⟨nz,lo,_⟩ := edge h live cross
    obtain ⟨out,hi⟩ := ih clear.tail (next h clear) nz
    unfold bill at lo
    exact ⟨out,by omega⟩

/-- Every legal path contributes a degree bound, regardless of signs of the entries. -/
theorem Path.bound {i j : Fin 2} {w : ℕ} (p : Path l i j w) (clear : Clear l) :
    strike l j i ≠ 0 ∧ w ≤ (strike l j i).natDegree := by
  have h : Ready (Pi.single i (1 : K[X])) l := by
    fin_cases i <;> simp [Ready]
  have z := path_bound p clear h (by simp)
  rw [Matrix.mulVec_single_one] at z
  simpa using z

end

end MatrixMortality.ClockPath
