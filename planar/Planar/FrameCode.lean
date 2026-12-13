import Planar.Etch

/-! # Recognizing the state before reading the signal -/

namespace Planar.Prism.Graph
open Mortality Compiler Tape Sieve
noncomputable section
variable {V : Type} (g : Graph V)

/-- Background plus the old mark, over the common denominator D. -/
def anchor (i : V) := g.ground+g.D*g.mark (g.u.loc i)

/-- Homogeneous numerator with an arbitrary extra mark. -/
def num (m a b : Int) := (g.ground+g.D*m)*b+g.D*g.gain*a

/-- State i with input stream a/b. -/
def point (i : V) (a b : Int) := integerVector (g.num (g.mark (g.u.loc i)) a b) (g.D*b)

theorem live (i : V) (a : Int) {b : Int} (unit : ¬P ∣ b) :
    LocalAt codingPrime (g.point i a b) := local_integerVector (mul_unit g.clear unit)

theorem quiet (i : V) : P^g.hall ∣ g.anchor i := dvd_add (dvd_mul_right _ _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (pow_dvd_pow _ (show g.hall≤g.origin by unfold origin; omega)) _) _)

/-- Congruence to the header, including the whole state field. -/
def Header (i : V) (x y : Int) := P^g.focus ∣ g.D*x-g.anchor i*y

theorem header (i : V) (a b : Int) :
    g.Header i (g.num (g.mark (g.u.loc i)) a b) (g.D*b) := by
  refine ⟨g.D*g.D*g.U*a,?_⟩
  unfold num anchor gain
  ring

theorem Header.quiet {g : Graph V} {i : V} {x y : Int} (h : g.Header i x y) :
    P^g.hall ∣ x := by
  have small : g.hall ≤ g.focus := by unfold focus origin; omega
  exact cancel_unit g.clear ((dvd_sub_left (dvd_mul_of_dvd_left (g.quiet i) y)).mp
    ((pow_dvd_pow P small).trans h))

private theorem ordered {i j : V} (lt : g.u.loc i < g.u.loc j)
    (hit : P^g.focus ∣ g.mark (g.u.loc i)-g.mark (g.u.loc j)) : False := by
  have small : g.origin+g.u.loc i+1≤g.focus := Nat.add_le_add_right (Nat.add_le_add_left (g.u.short i) g.origin) 1 |>.trans g.bounds.2.2.1
  have next := (pow_dvd_pow P small).trans hit
  unfold mark at next
  rw [← pow_add,← pow_add] at next
  have bad := (dvd_sub_left (pow_dvd_pow P (show g.origin+g.u.loc i+1≤g.origin+g.u.loc j by omega))).mp next
  rw [pow_succ] at bad
  have hitOne := dvd_mul_of_dvd_left bad (1:Int)
  have unit : P ∣ 1 := (mul_dvd_mul_iff_left (by exact pow_ne_zero _ (by decide : P≠0))).mp hitOne
  exact (by decide : ¬P ∣ 1) unit

theorem Header.unique {g : Graph V} {x y : Int} {i j : V} (unit : ¬P ∣ y)
    (first : g.Header i x y) (second : g.Header j x y) : i=j := by
  have div := dvd_sub second first
  rw [show g.D*x-g.anchor j*y-(g.D*x-g.anchor i*y) =
      y*(g.D*(g.mark (g.u.loc i)-g.mark (g.u.loc j))) by unfold anchor; ring] at div
  have small := cancel_unit g.clear (cancel_unit unit div)
  rcases lt_trichotomy (g.u.loc i) (g.u.loc j) with lt|eq|gt
  · exact (g.ordered lt small).elim
  · exact g.u.unique eq
  · exact (g.ordered gt (by rw [← neg_sub]; exact dvd_neg.mpr small)).elim

theorem match_point {x y a b : Int} {i : V} (unit : ¬P ∣ b)
    (same : SameLine (integerVector x y) (g.point i a b)) : g.Header i x y := by
  have hit := dvd_mul_of_dvd_right (g.header i a b) y
  refine cancel_unit (mul_unit g.clear unit) ?_
  rw [show g.D*b*(g.D*x-g.anchor i*y) =
      y*(g.D*g.num (g.mark (g.u.loc i)) a b-g.anchor i*(g.D*b)) by
        linear_combination g.D*cross same]
  exact hit

theorem inject {i j : V} {a b c d : Int} (hb : ¬P ∣ b) (hd : ¬P ∣ d)
    (same : SameLine (g.point i a b) (g.point j c d)) : i=j ∧ a*d=c*b := by
  have eq := Header.unique (mul_unit g.clear hb) (g.header i a b) (g.match_point hd same)
  subst j
  have nz : g.D*g.D*g.gain ≠ 0 := mul_ne_zero (mul_ne_zero (unit_ne g.clear) (unit_ne g.clear))
    (mul_ne_zero (pow_ne_zero _ (by decide : P≠0)) (unit_ne g.unscaled))
  refine ⟨rfl,mul_left_cancel₀ nz ?_⟩
  have hit := cross same
  unfold num at hit
  linear_combination hit

end
end Planar.Prism.Graph
