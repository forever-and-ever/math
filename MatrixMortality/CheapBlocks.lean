import Mathlib.Algebra.Order.Archimedean.Real.Basic
import MatrixMortality.ReversePeaks

/-!
# Buying denominator depth with real height

At first depth zero, a finite choice of blocks can force the second
depth down. They need not increase the real height. The price per
unit of depth determines whether the forward guard can still bound
the full search.
-/

namespace MatrixMortality.CheapBlocks

open Relation ReversePeaks

variable {r s L K t : ℝ}

/-- If all points of bounded second depth have bounded height, blocks
paying at most t per unit of second depth give a linear height ceiling.
P describes the block endpoints, not necessarily the pruned graph. -/
theorem ceiling (P : Point → Prop) {C T δ : ℝ} (tp : 0 ≤ t) (drop : 0 < δ)
    (base : ∀ x, P x → x.e ≤ C → x.height ≤ T)
    (block : ∀ x, P x → C < x.e → T < x.height →
      ∃ y, P y ∧ y.e + δ ≤ x.e ∧ x.height - t*x.e ≤ y.height - t*y.e) :
    ∀ x, P x → x.height ≤ T + t*x.e := by
  have descend : ∀ (n : ℕ) x, P x → x.e < n*δ → x.height ≤ T + t*x.e := by
    intro n
    induction n with
    | zero =>
      intro x _ small
      exact (x.epos.not_gt (by simpa using small)).elim
    | succ n ih =>
      intro x px small
      have nat := Nat.cast_succ (R := ℝ) n
      have limit : x.e < n*δ + δ := by simpa only [nat, add_mul, one_mul] using small
      rcases le_or_gt x.height T with low | high
      · exact low.trans (le_add_of_nonneg_right (mul_nonneg tp x.epos))
      have deep : C < x.e := lt_of_not_ge fun shallow => high.not_ge (base x px shallow)
      obtain ⟨y, py, paid, cost⟩ := block x px deep high
      have less : y.e < n*δ := by linarith only [paid, limit]
      linarith only [ih y py less, cost]
  intro x px
  obtain ⟨n, above⟩ := exists_nat_gt (x.e / δ)
  exact descend n x px ((div_lt_iff₀ drop).mp above)

/-- The second depth cannot fall faster than one on the rising step,
and cannot fall at all on the translated step. -/
inductive Move (r s L : ℝ) (x y : Point) : Prop where
  | rise (h : y.height = x.height + 1) (down : 0 < x.d → x.d + 1 ≤ y.d)
      (up : y.e = max (x.e - 1) 0)
  | fall (h : L + max y.height 0 ≤ x.height) (down : x.d ≤ y.d + r)
      (up : x.e ≤ y.e) (cost : y.e ≤ x.e + s)

private theorem Move.step {x y : Point} (move : Move r s L x y) : Step r s L x y := by
  cases move with
  | rise h d e => exact .rise h d e.le
  | fall h d _ e => exact .fall h d e

private def balance (t : ℝ) (x : Point) : ℝ := x.height - (1+t)*x.d - t*x.e

private theorem charge {x y : Point} {T : ℝ} (tp : 0 ≤ t) (gap : (1+t)*r < L)
    (move : Move r s L x y) (cap : x.d = 0 → x.height ≤ T + t*x.e) :
    balance t y ≤ max (balance t x) (T + (1+t)) := by
  unfold balance
  have pos : 0 ≤ 1+t := by linarith only [tp]
  cases move with
  | fall h debt increase _ =>
    have loss := mul_le_mul_of_nonneg_left debt pos
    have bill := mul_le_mul_of_nonneg_left increase tp
    exact le_max_of_le_left (by linarith only [gap, h, le_max_left y.height 0, loss, bill])
  | rise h d e =>
    have floor : x.e - 1 ≤ y.e := (le_max_left _ _).trans e.ge
    have cost := mul_le_mul_of_nonneg_left floor tp
    rcases x.dpos.eq_or_lt with zero | deep
    · have depth := mul_nonneg pos y.dpos
      exact le_max_of_le_right (by linarith only [cap zero.symm, cost, h, depth])
    · have depth := mul_le_mul_of_nonneg_left (d deep) pos
      exact le_max_of_le_left (by linarith only [cost, h, depth])

/-- The linear ceiling is needed only when the first depth vanishes.
A second potential controls all visits to small second depth. -/
theorem bounded (rp : 0 ≤ r) (sp : 0 ≤ s) (tp : 0 ≤ t) (gap : (1+t)*r < L)
    (drift : s ≤ L) (K T : ℝ) (z : Point) :
    ∃ B : ℝ, ∀ y, ReflTransGen (fun x y => Move r s L x y ∧ Guard r L K y ∧
      (x.d = 0 → x.height ≤ T + t*x.e)) z y → y.height ≤ B ∧ y.d ≤ B ∧ y.e ≤ B := by
  let reach := ReflTransGen (fun x y => Move r s L x y ∧ Guard r L K y ∧
    (x.d = 0 → x.height ≤ T + t*x.e)) z
  let C := max 0 (max (balance t z) (T + (1+t)))
  have credit : ∀ x, reach x → balance t x ≤ C := by
    intro x path
    induction path with
    | refl => exact le_max_of_le_right (le_max_left _ _)
    | tail _ edge ih =>
      exact (charge tp gap edge.1 edge.2.2).trans
        (max_le ih (le_max_of_le_right (le_max_right _ _)))
  let D := (K + r*(C+t))/(L-(1+t)*r)
  let H := max z.height (C+t+(1+t)*D)
  have shallow : ∀ x, reach x → x.e ≤ 1 → x.height ≤ H := by
    intro x path small
    have funds : x.height - (1+t)*x.d - t*x.e ≤ C := credit x path
    cases path with
    | refl => exact le_max_left _ _
    | tail _ edge =>
      have guard : L*x.d ≤ K + r * max x.height 0 := edge.2.1
      have pos : 0 ≤ 1+t := by linarith only [tp]
      have size : x.height ≤ C+t+(1+t)*x.d := by
        linarith only [funds, mul_le_mul_of_nonneg_left small tp]
      have bound := max_le size (add_nonneg (add_nonneg (le_max_left _ _) tp)
        (mul_nonneg pos x.dpos))
      have depth : x.d ≤ D := (le_div_iff₀ (sub_pos.mpr gap)).mpr
        (by linarith only [guard, mul_le_mul_of_nonneg_left bound rp])
      exact le_max_of_le_right (size.trans
        (add_le_add_right (mul_le_mul_of_nonneg_left depth pos) (C+t)))
  let M := max 0 (max (z.height + z.e) (H+1))
  have combined : ∀ x, reach x → x.height + x.e ≤ M := by
    intro x path
    induction path with
    | refl => exact le_max_of_le_right (le_max_left _ _)
    | @tail a b past edge ih =>
      cases edge.1 with
      | rise h _ e =>
        rcases le_total a.e 1 with low | full
        · have empty : b.e = 0 := e.trans (max_eq_right (sub_nonpos.mpr low))
          exact le_max_of_le_right (le_max_of_le_right
            (by linarith only [empty, h, shallow a past low]))
        · have spent : b.e = a.e - 1 := e.trans (max_eq_left (sub_nonneg.mpr full))
          linarith only [spent, h, ih]
      | fall h _ _ cost => linarith only [cost, h, le_max_left b.height 0, drift, ih]
  have positive : 0*r < L := by linarith only [gap, rp, mul_nonneg tp rp]
  obtain ⟨B, cutoff⟩ := ReversePeaks.bounded (K := K) rp sp le_rfl positive drift
    (show 0 ≤ M from le_max_left _ _) z
  refine ⟨B, fun y path => cutoff y ?_⟩
  induction path with
  | refl => exact .refl
  | @tail a b past edge ih =>
    have height := (le_add_of_nonneg_right b.epos).trans
      (combined b (.tail past edge))
    exact .tail ih ⟨edge.1.step, edge.2.1, by simpa only [score, zero_mul, add_zero] using height⟩

end MatrixMortality.CheapBlocks
