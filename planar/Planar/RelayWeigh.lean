import Planar.RelayInterlock

/-!
# Finite Laurent accounts on the physical line
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- Evaluate a signed board on any finite support. Negative positions
are allowed, so shifts never discard an early term. -/
def Weigh (R : ℚ) (f : ℤ → ℤ) (v : ℚ) : Prop :=
  ∃ s : Finset ℤ, (∀ i, f i ≠ 0 → i ∈ s) ∧ (∑ i ∈ s, R^i * f i) = v

namespace Weigh

variable {R v w : ℚ} {f h : ℤ → ℤ}

theorem total (ok : Weigh R f v) {s : Finset ℤ} (support : ∀ i, f i ≠ 0 → i ∈ s) :
    ∑ i ∈ s, R^i * f i = v := by
  obtain ⟨u,inside,eq⟩ := ok
  have enlarge (a : Finset ℤ) (cover : ∀ i, f i ≠ 0 → i ∈ a) (sub : a ⊆ s ∪ u) :
      ∑ i ∈ a, R^i * f i = ∑ i ∈ s ∪ u, R^i * f i := by
    refine Finset.sum_subset sub fun i _ miss => ?_
    simp [of_not_not (mt (cover i) miss)]
  exact (enlarge s support Finset.subset_union_left).trans
    ((enlarge u inside Finset.subset_union_right).symm.trans eq)

theorem zero (R : ℚ) : Weigh R (fun _ => 0) 0 := ⟨∅,by simp,by simp⟩

theorem lamp_at (R : ℚ) (a : ℤ) : Weigh R (fun z => lamp (z = a)) (R^a) :=
  ⟨{a},by simp [lamp],by simp [lamp]⟩

theorem add (a : Weigh R f v) (b : Weigh R h w) :
    Weigh R (fun i => f i + h i) (v+w) := by
  obtain ⟨s,hs,eq⟩ := a
  obtain ⟨t,ht,line⟩ := b
  have a : Weigh R f v := ⟨s,hs,eq⟩
  have b : Weigh R h w := ⟨t,ht,line⟩
  have l : ∀ i, f i ≠ 0 → i ∈ s ∪ t := fun i nz => Finset.mem_union_left _ (hs i nz)
  have r : ∀ i, h i ≠ 0 → i ∈ s ∪ t := fun i nz => Finset.mem_union_right _ (ht i nz)
  refine ⟨s ∪ t,?_,?_⟩
  · intro i nz
    by_contra miss
    exact nz (by simp only [of_not_not (mt (l i) miss),of_not_not (mt (r i) miss),add_zero])
  · simp only [Int.cast_add,mul_add,Finset.sum_add_distrib,a.total l,b.total r]

theorem mul (a : Weigh R f v) (c : ℤ) :
    Weigh R (fun i => c * f i) (c*v) := by
  obtain ⟨s,cover,eq⟩ := a
  refine ⟨s,fun i nz => cover i (right_ne_zero_of_mul nz),?_⟩
  rw [← eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul,mul_left_comm]

theorem neg (a : Weigh R f v) : Weigh R (fun i => -f i) (-v) := by
  simpa using a.mul (-1)

theorem sub (a : Weigh R f v) (b : Weigh R h w) :
    Weigh R (fun i => f i - h i) (v-w) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem shift (a : Weigh R f v) (nz : R ≠ 0) (k : ℤ) :
    Weigh R (fun i => f (i-k)) (R^k*v) := by
  obtain ⟨s,cover,eq⟩ := a
  refine ⟨s.image (k+·),fun i h => Finset.mem_image.mpr ⟨i-k,cover _ h,by omega⟩,?_⟩
  rw [Finset.sum_image (fun i _ j _ => add_left_cancel),← eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_sub_cancel_left,zpow_add₀ nz,mul_assoc]

theorem sum {α : Type} {s : Finset α} {a : α → ℤ → ℤ} {b : α → ℚ}
    (ok : ∀ j ∈ s, Weigh R (a j) (b j)) :
    Weigh R (fun i => ∑ j ∈ s, a j i) (∑ j ∈ s, b j) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero R
  | @insert k s hk ih =>
    have cut := ih (fun j hj => ok j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hk] using (ok k (Finset.mem_insert_self ..)).add cut

theorem list {α : Type} {l : List α} {a : α → ℤ → ℤ} {b : α → ℚ}
    (ok : ∀ j ∈ l, Weigh R (a j) (b j)) :
    Weigh R (fun i => (l.map fun j => a j i).sum) (l.map b).sum := by
  induction l with
  | nil => simpa using zero R
  | cons k l ih =>
    have cut := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    simpa only [List.map_cons,List.sum_cons] using (ok k List.mem_cons_self).add cut

end Weigh

end

end Planar.Relay
