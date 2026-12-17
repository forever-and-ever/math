import Planar.RelayGird

/-!
# Laurent sums between two physical cuts
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- Price between two centres; both indices are measured in cells. -/
def portion (R : ℚ) (f : ℤ → ℚ) (z : ℤ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, R^(z+i)*f (z+i)

namespace portion

variable (R : ℚ) (f h : ℤ → ℚ) (z : ℤ) (n : ℕ)

theorem zero : portion R f z 0 = 0 := by simp [portion]

theorem succ : portion R f z (n+1) = R^z*f z + portion R f (z+1) n := by
  rw [portion,portion,Finset.sum_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  rw [add_comm]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [show z+((i:ℤ)+1) =
    z+1+i by omega])

theorem append (b : ℕ) :
    portion R f z (n+b) = portion R f z n + portion R f (z+n) b := by
  rw [portion,portion,portion,Finset.sum_range_add]
  simp only [Nat.cast_add,add_assoc]

theorem add :
    portion R (fun i => f i+h i) z n = portion R f z n + portion R h z n := by
  simp only [portion,mul_add,Finset.sum_add_distrib]

theorem sub :
    portion R (fun i => f i-h i) z n = portion R f z n - portion R h z n := by
  simp only [portion,mul_sub,Finset.sum_sub_distrib]

theorem scale (d : ℚ) :
    portion R (fun i => d*f i) z n = d*portion R f z n := by
  rw [portion,portion,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem congr (same : ∀ i, z ≤ i → i < z+n → f i = h i) :
    portion R f z n = portion R h z n := by
  refine Finset.sum_congr rfl fun i mem => ?_
  have hi := Finset.mem_range.mp mem
  rw [same _ (by omega) (by omega)]

theorem total {g : ℤ → ℤ} {v : ℚ} (price : Weigh R g v)
    (inside : ∀ i, g i ≠ 0 → z ≤ i ∧ i < z+n) :
    portion R (fun i => (g i:ℚ)) z n = v := by
  let addr := fun i : ℕ => z+(i:ℤ)
  have cover : ∀ i, g i ≠ 0 → i ∈ (Finset.range n).image addr := by
    intro i nz
    have h := inside i nz
    exact Finset.mem_image.mpr ⟨(i-z).toNat,Finset.mem_range.mpr (by omega),
      by unfold addr; omega⟩
  have inj : Function.Injective addr :=
    fun _ _ eq => Int.ofNat_inj.mp (add_left_cancel eq)
  have eq := price.total cover
  rw [Finset.sum_image inj.injOn] at eq
  exact eq

theorem last {g : ℤ → ℤ} {v : ℚ} (price : Weigh R g v)
    (inside : ∀ i, g i ≠ 0 → z ≤ i ∧ i ≤ z+n) :
    portion R (fun i => (g i:ℚ)) z n + R^(z+n)*(g (z+n):ℚ) = v := by
  have cover := total R z (n+1) price (fun i miss => by have := inside i miss; omega)
  rw [portion,Finset.sum_range_succ] at cover
  exact cover

end portion

end

end Planar.Relay
