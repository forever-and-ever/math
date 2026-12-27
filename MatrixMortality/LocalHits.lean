import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Local hits and simultaneous returns

A sparse set of missing edges can be avoided at every gap in finitely
many circuits sharing a vertex. A single walk on valuation vectors then
finds a nonempty product with zero total valuation. The compact branch
uses a finite cut in the group instead.
-/

namespace MatrixMortality.LocalHits

open Finset
open scoped Matrix

section Gaps

private theorem avoid {α β : Type*} (s : Finset α) (bad : Finset β)
    {κ : Type*} [Fintype κ] (f : κ → α → β) (inj : ∀ k, Set.InjOn (f k) s)
    (small : Fintype.card κ * bad.card < s.card) :
    ∃ z ∈ s, ∀ k, f k z ∉ bad := by
  classical
  let loss (k : κ) := s.filter fun z => f k z ∈ bad
  have bound (k : κ) : (loss k).card ≤ bad.card :=
    card_le_card_of_injOn (f k) (fun _ hz => (mem_filter.mp hz).2)
      ((inj k).mono (fun _ hz => (mem_filter.mp hz).1))
  have room : (univ.biUnion loss).card < s.card := calc
    _ ≤ ∑ k, (loss k).card := card_biUnion_le
    _ ≤ ∑ _k : κ, bad.card := sum_le_sum fun k _ => bound k
    _ = Fintype.card κ * bad.card := sum_const_nat fun _ _ => rfl
    _ < _ := small
  obtain ⟨z, hz, free⟩ := exists_mem_notMem_of_card_lt_card room
  exact ⟨z, hz, fun k lost => free (mem_biUnion.mpr
    ⟨k, mem_univ k, mem_filter.mpr ⟨hz, lost⟩⟩)⟩

private def slot (i : ℕ) (p : ℕ × ℕ) := p.1 + i * p.2

private theorem distinct {i j : ℕ} (ne : i ≠ j) {p q : ℕ × ℕ}
    (a : slot i p = slot i q) (b : slot j p = slot j q) : p = q := by
  have h : (↑i - ↑j : ℤ) * (↑p.2 - ↑q.2) = 0 := by
    have ai : (p.1 : ℤ) + i * p.2 = q.1 + i * (q.2 : ℤ) := by exact_mod_cast a
    have bj : (p.1 : ℤ) + j * p.2 = q.1 + j * (q.2 : ℤ) := by exact_mod_cast b
    linarith
  have same : p.2 = q.2 := by
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (sub_ne_zero.mpr (mt Int.ofNat_inj.mp ne)))
    exact_mod_cast eq
  exact Prod.ext (Nat.add_right_cancel (by simpa only [slot, same] using a : p.1 + i * q.2 =
    q.1 + i * q.2)) same

/-- Variable i has a list of distinct departures and of distinct arrivals.
Choose one index per variable so that no specified gap from an arrival
to another variable's departure meets the exceptional set. We use slots
u + i v; two different slots determine the whole assignment. -/
theorem select {α κ : Type*} [Fintype κ] (bad : Finset (α × α)) (n r : ℕ)
    (arrival departure : ℕ → ℕ → α) (i j : κ → ℕ)
    (gap : ∀ k, i k ≠ j k) (left : ∀ k, i k < r) (right : ∀ k, j k < r)
    (ha : ∀ l < r, Set.InjOn (arrival l) ↑(range (r * n)))
    (hd : ∀ l < r, Set.InjOn (departure l) ↑(range (r * n)))
    (small : Fintype.card κ * bad.card < n * n) :
    ∃ f : ℕ → ℕ, (∀ l < r, f l < r * n) ∧
      ∀ k, (arrival (i k) (f (i k)), departure (j k) (f (j k))) ∉ bad := by
  let box := range n ×ˢ range n
  let edge (k : κ) (z : ℕ × ℕ) :=
    (arrival (i k) (slot (i k) z), departure (j k) (slot (j k) z))
  have fit {z : ℕ × ℕ} (hz : z ∈ box) {l : ℕ} (hl : l < r) :
      slot l z ∈ range (r * n) := by
    obtain ⟨a, b⟩ := mem_product.mp hz
    have lt := Nat.add_lt_add_of_lt_of_le (mem_range.mp a)
      (Nat.mul_le_mul_left l (mem_range.mp b).le)
    exact mem_range.mpr (lt.trans_le (by
      simpa only [Nat.succ_mul, add_comm] using Nat.mul_le_mul_right n hl))
  have inj (k : κ) : Set.InjOn (edge k) box := by
    intro p hp q hq eq
    exact distinct (gap k)
      (ha _ (left k) (fit hp (left k)) (fit hq (left k)) (congrArg Prod.fst eq))
      (hd _ (right k) (fit hp (right k)) (fit hq (right k)) (congrArg Prod.snd eq))
  obtain ⟨z, hz, good⟩ := avoid box bad edge inj (by simpa [box, card_product] using small)
  exact ⟨fun l => slot l z, fun _ hl => mem_range.mp (fit hz hl), good⟩

end Gaps
/-- Rational representatives of the two-dimensional transformations. -/
abbrev Plane := Matrix (Fin 2) (Fin 2) ℚ

/-- Vectors with the representative fixed. -/
abbrev Column := Fin 2 → ℚ


private theorem frame {v : Column} (nz : v ≠ 0) :
    ∃ F : Plane, F.det = 1 ∧ F.col 0 = v := by
  by_cases hx : v 0 = 0
  · have hy : v 1 ≠ 0 := by
      intro eq
      refine nz (funext fun i => ?_)
      fin_cases i
      · exact hx
      · exact eq
    refine ⟨!![v 0, -(v 1)⁻¹; v 1, 0], by simp [Matrix.det_fin_two, hy], ?_⟩
    funext i
    fin_cases i <;> rfl
  · refine ⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [Matrix.det_fin_two, hx], ?_⟩
    funext i
    fin_cases i <;> rfl

private theorem affine {A F : Plane} {v : Column} (unit : F.det = 1)
    (col : F.col 0 = v) (fixed : A *ᵥ v = v) :
    ∃ b : ℚ, F.adjugate * A * F = !![1, b; 0, A.det] := by
  let T := F.adjugate * A * F
  have first : T.col 0 = Pi.single 0 1 := by
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      col, ← Matrix.mulVec_mulVec, fixed, ← col, ← Matrix.mulVec_single_one,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, unit, one_smul, Matrix.one_mulVec]
  have a : T 0 0 = 1 := by simpa using congrFun first 0
  have c : T 1 0 = 0 := by simpa using congrFun first 1
  have d : T.det = A.det := by
    simp only [T, Matrix.det_mul, Matrix.det_adjugate, unit, one_pow, one_mul, mul_one]
  have last : T 1 1 = A.det := by simpa [Matrix.det_fin_two, a, c] using d
  exact ⟨T 0 1, (Matrix.eta_fin_two T).trans (by rw [a, c, last])⟩

/-- Every loop normalized to fix the column has a common triangular
frame. Its lower diagonal entry is the normalized determinant. -/
theorem loopFrame {v : Column} (nz : v ≠ 0) :
    ∃ F : Plane, F.det = 1 ∧ F.col 0 = v ∧ ∀ A : Plane, A *ᵥ v = v →
      ∃ b : ℚ, F.adjugate * A * F = !![1, b; 0, A.det] := by
  obtain ⟨F, unit, col⟩ := frame nz
  exact ⟨F, unit, col, fun _ fixed => affine unit col fixed⟩

/-- If every left coset of a subgroup sees a change of colour and only
finitely many vertices have an outgoing edge changing colour, the coset
space is finite. Edges here multiply on the right. -/
theorem finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    {A : Set G} (generate : Submonoid.closure A = H.toSubmonoid) (colour : G → Prop)
    (cut : {x | ∃ a ∈ A, ¬ (colour (x * a) ↔ colour x)}.Finite)
    (both : ∀ g : G, ∃ h ∈ H, ¬ (colour (g * h) ↔ colour g)) :
    Finite (G ⧸ H) := by
  refine Set.finite_univ_iff.mp (Set.Finite.of_surjOn (QuotientGroup.mk (s := H)) ?_ cut)
  rintro z -
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  by_contra miss
  have same {h : G} (path : h ∈ Submonoid.closure A) :
      ∀ k ∈ H, colour (g * k * h) ↔ colour (g * k) := by
    induction path using Submonoid.closure_induction with
    | mem a ha =>
      intro k hk
      have coset : (↑(g * k) : G ⧸ H) = ↑g := by
        symm
        exact QuotientGroup.eq.mpr (by simpa using hk)
      exact of_not_not fun change => miss ⟨g * k, ⟨a, ha, change⟩, coset⟩
    | one => simp
    | mul x y hx _ left right =>
      intro k hk
      have hx' : x ∈ H := (H.mem_toSubmonoid x).mp (generate ▸ hx)
      rw [← mul_assoc, mul_assoc g k x]
      exact (right _ (H.mul_mem hk hx')).trans (by simpa only [mul_assoc] using left k hk)
  obtain ⟨h, hh, flip⟩ := both g
  have path : h ∈ Submonoid.closure A := generate.symm ▸ (H.mem_toSubmonoid h).mpr hh
  exact flip (by simpa only [mul_one] using same path 1 H.one_mem)

section Balance

variable {ι : Type*} [Fintype ι]

private def energy (x : ι → ℤ) := ∑ i, x i ^ 2

private theorem energy_step (x y : ι → ℤ) :
    energy (x + y) = energy x + 2 * (∑ i, x i * y i) + energy y := by
  simp only [energy, Pi.add_apply, add_sq, mul_sum, sum_add_distrib, mul_assoc]

omit [Fintype ι] in
private theorem segment {P : (ι → ℤ) → Prop} (add : ∀ x y, P x → P y → P (x + y))
    (a : ℕ → ι → ℤ) (walk : ∀ n, P (a (n+1) - a n)) {i j : ℕ} (lt : i < j) :
    P (a j - a i) := by
  induction j, lt using Nat.le_induction with
  | base => exact walk i
  | succ k _ ih =>
    simpa only [sub_add_sub_cancel] using add _ _ (walk k) ih

/-- No constant term is assumed available. If each state has an available
bounded step opposing its largest coordinate in the dot product, then a
nonempty sequence of steps sums to zero. -/
theorem balance [Nonempty ι] (P : (ι → ℤ) → Prop)
    (add : ∀ x y, P x → P y → P (x + y)) (L : ℤ) (pos : 0 ≤ L)
    (steps : ∀ x : ι → ℤ, ∃ y, P y ∧ (∑ i, y i ^ 2) ≤ L ∧
      ∀ p, (∑ i, x i * y i) ≤ -|x p|) : P 0 := by
  classical
  choose v good using steps
  let K := (Fintype.card ι : ℤ) * L^2 + L
  have bound (x : ι → ℤ) (hx : energy x ≤ K) : energy (x + v x) ≤ K := by
    obtain ⟨p, _, largest⟩ := exists_max_image univ (fun i => |x i|) univ_nonempty
    have dot := (good x).2.2 p
    have cost : energy (v x) ≤ L := (good x).2.1
    rw [energy_step]
    by_cases big : L ≤ |x p|
    · linarith
    · have small : energy x ≤ (Fintype.card ι : ℤ) * L^2 := calc
        _ ≤ ∑ _i : ι, L^2 := sum_le_sum fun i hi =>
          sq_le_sq.mpr (((largest i hi).trans (le_of_not_ge big)).trans (le_abs_self L))
        _ = _ := by simp
      unfold K
      linarith [abs_nonneg (x p)]
  let a (n : ℕ) : ι → ℤ := (fun x => x + v x)^[n] 0
  have next (n : ℕ) : a (n+1) = a n + v (a n) := Function.iterate_succ_apply' _ n _
  have bounded (n : ℕ) : energy (a n) ≤ K := by
    induction n with
    | zero =>
      have zero : energy (a 0) = 0 := by simp [a, energy]
      rw [zero]
      unfold K
      positivity
    | succ n ih =>
      rw [next]
      exact bound _ ih
  let box := {x : ι → ℤ | ∀ i, x i ∈ Set.Icc (-K) K}
  have finite : box.Finite := Set.Finite.pi' fun _ => Set.finite_Icc _ _
  let _ := finite.fintype
  have inside (n : ℕ) : a n ∈ box := by
    intro i
    have sq : a n i ^ 2 ≤ K :=
      (single_le_sum (f := fun j => a n j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans
        (bounded n)
    have integer (z : ℤ) : z ≤ z^2 := by
      rcases le_or_gt z 0 with neg | pos'
      · exact neg.trans (sq_nonneg _)
      · nlinarith [show 1 ≤ z by omega]
    exact ⟨by nlinarith [integer (-a n i)], (integer _).trans sq⟩
  have walk (n : ℕ) : P (a (n+1) - a n) := by
    rw [next, add_sub_cancel_left]
    exact (good _).1
  obtain ⟨i, j, ne, same⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => (⟨a n, inside n⟩ : box))
  have eq : a i = a j := congrArg Subtype.val same
  rcases ne.lt_or_gt with lt | gt
  · simpa only [eq, sub_self] using segment add a walk lt
  · simpa only [eq, sub_self] using segment add a walk gt

end Balance

/-- To obtain a useful dot product, it suffices to beat a uniform error
in one designated coordinate and pay at most that error everywhere else.
The coordinate can depend on the current vector. -/
theorem counterweight {ι : Type*} [Fintype ι] [Nonempty ι] (C : ℤ) (pos : 0 ≤ C)
    (x : ι → ℤ) :
    ∃ p, ∀ y : ι → ℤ, x p * y p ≤ -((Fintype.card ι : ℤ) * C + 1) * |x p| →
      (∀ i, x i * y i ≤ C * |x i|) → ∀ i, (∑ j, x j * y j) ≤ -|x i| := by
  classical
  obtain ⟨p, mem, big⟩ := exists_max_image univ (fun i => |x i|) univ_nonempty
  refine ⟨p, fun y main error i => ?_⟩
  have rest : ∑ j ∈ univ.erase p, x j * y j ≤ (Fintype.card ι : ℤ) * (C * |x p|) := calc
    _ ≤ ∑ _j ∈ univ.erase p, C * |x p| := sum_le_sum fun j _ =>
      (error j).trans (mul_le_mul_of_nonneg_left (big j (mem_univ _)) pos)
    _ ≤ ∑ _j : ι, C * |x p| := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => mul_nonneg pos (abs_nonneg _))
    _ = _ := by simp
  rw [← sum_erase_add _ _ mem]
  linarith [big i (mem_univ i)]

end MatrixMortality.LocalHits
