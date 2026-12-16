import Planar.RelayLattice

/-!
# Finite intermediate states

A contracting radix bounds all the suffixes by a geometric sum.
The denominator bound at a cut then confines the intermediate values
to a finite piece of a rational lattice.
-/

namespace Planar.Relay.Lattice

variable {A B : Set ℚ} {x y r b : ℚ}

theorem Chain.size (p : Chain r A x y) (small : |r| ≤ 1/2)
    (digits : ∀ z ∈ A, |z| ≤ b) (bound : |y| ≤ 2*b) : |x| ≤ 2*b := by
  induction p with
  | nil => exact bound
  | @step d a z hd _ ih =>
    have cap := mul_le_mul_of_nonneg_right small (abs_nonneg a)
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    linarith only [cap,digits d hd,ih bound]

theorem bounded {h : ℤ} (nonzero : h ≠ 0) (b : ℚ) :
    {y | Clears h y ∧ |y| ≤ b}.Finite := by
  obtain ⟨n,big⟩ := exists_nat_gt (|(h:ℚ)| * b)
  have cap := (Set.finite_Icc (-(n : ℤ)) n).image (fun i : ℤ => (i : ℚ)/h)
  refine cap.subset ?_
  rintro z ⟨⟨i,eq⟩,size⟩
  have high : |i| ≤ (n : ℤ) := by
    have le : |(i:ℚ)| ≤ n := by
      rw [← eq,abs_mul]
      exact (mul_le_mul_of_nonneg_left size (abs_nonneg _)).trans big.le
    exact_mod_cast le
  exact ⟨i,abs_le.mp high,(div_eq_iff (by exact_mod_cast nonzero : (h:ℚ) ≠ 0)).mpr
    (eq.symm.trans (mul_comm ..))⟩

/-- All cuts on paths from an origin to a finite set of final states. -/
def cuts (r x : ℚ) (A B : Set ℚ) :=
  {y | Chain r A x y ∧ ∃ z ∈ B, Chain r A y z}

theorem finite (x : ℚ) (small : |r| ≤ 1/2) (letters : A.Finite) (ends : B.Finite) :
    (cuts r x A B).Finite := by
  have all := (letters.union ends).insert x
  obtain ⟨h,nonzero,paid⟩ := common all
  obtain ⟨b,cap⟩ := (all.image (fun v : ℚ => |v|)).bddAbove
  have fee : ∀ d ∈ A, Clears h d := fun d hd => paid _ (Set.mem_insert_of_mem _ (.inl hd))
  have size : ∀ d ∈ A, |d| ≤ b :=
    fun d hd => cap (Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (.inl hd)))
  refine (bounded nonzero (2*b)).subset ?_
  rintro y ⟨left,z,hz,right⟩
  have last : z ∈ insert x (A ∪ B) := Set.mem_insert_of_mem _ (.inr hz)
  have hi : |z| ≤ b := cap (Set.mem_image_of_mem _ last)
  exact ⟨middle left right fee (paid _ (Set.mem_insert ..)) (paid _ last),
    right.size small size (by linarith [abs_nonneg z])⟩

end Planar.Relay.Lattice
