import Planar.RelayArrears

/-!
# Truncating a shifted response on a half-open interval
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

namespace portion

variable {R : ℚ} {f : ℤ → ℚ}

theorem empty {z : ℤ} {n : ℕ} (h : ∀ i, z ≤ i → i < z+n → f i = 0) :
    portion R f z n = 0 := by
  rw [congr R f (fun _ => 0) z n h]
  simp [portion]

theorem shift (nz : R ≠ 0) (f : ℤ → ℚ) (z k : ℤ) (n : ℕ) :
    R^k * portion R f z n = portion R (fun i => f (i-k)) (z+k) n := by
  rw [portion,portion,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : z+k+i-k = z+i := by omega
  simp only [eq,← mul_assoc,← zpow_add₀ nz,show k+(z+i) = z+k+i by omega]

theorem spill (nz : R ≠ 0) (z : ℤ) (n : ℕ) (k : ℤ) (pos : 0 ≤ k)
    (support : ∀ i, i < z ∨ z+n ≤ i → f i = 0) :
    R^k*portion R f z n - portion R (fun i => f (i-k)) z n =
      portion R (fun i => f (i-k)) (z+n) k.toNat := by
  have start : portion R (fun i => f (i-k)) z k.toNat = 0 :=
    empty fun i _ hi => support _ (.inl (by omega))
  have double := append R (fun i => f (i-k)) z k.toNat n
  rw [start,zero_add,Int.toNat_of_nonneg pos,Nat.add_comm,append] at double
  rw [shift nz,← double,add_sub_cancel_left]

theorem sum {α : Type} [Fintype α] (R : ℚ) (p : α → ℤ → ℚ) (z : ℤ) (n : ℕ) :
    portion R (fun i => ∑ j, p j i) z n = ∑ j, portion R (p j) z n := by
  simp only [portion,Finset.mul_sum]
  rw [Finset.sum_comm]

end portion

namespace Angles

variable (c : Angles g target) (p : Plan g target) (x : Grid g target)

/-- Change in the activation at a cell, before applying the mask. -/
def change (z : ℤ) : ℚ := c.fire x z - (c.fire p.grid z : ℚ)

theorem changed (z : ℤ) :
    (c.fast x z : ℚ) - c.fast p.grid z =
      ∑ j : Jet g target, (Jet.sign j : ℚ)*c.change p x (z-c.tap j) := by
  simp only [fast,change,Int.cast_sum,Int.cast_mul,mul_sub,Finset.sum_sub_distrib]

theorem change_small (m : Rig) (safe : Switched x) (z : ℤ) :
    Meter m.place 1 (c.change p x z) := by
  rcases c.fire_bit safe z with a|a <;> rcases c.fire_bit p.switched z with b|b <;>
    simp [change,a,b] <;> first | exact Meter.one | exact Meter.one.neg |
      exact Meter.zero.relax (by norm_num)

end Angles

end

end Planar.Relay
