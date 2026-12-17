import Planar.RelayNest

/-!
# A signed digit budget for the unconsumed tail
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

/-- A remainder with a uniform bound after removing a signed
number of digits. The exponent is measured in physical digits. -/
def Behind (m : Rig) (B : ℚ) (i : ℤ) (x : ℚ) :=
  ∃ y, Meter m.place B y ∧ x = m.r^i * y

namespace Behind

variable {m : Rig} {B C x y : ℚ} {i j : ℤ}

theorem deferred {n : ℕ} (h : Deferred m.place B n x) : Behind m B n x := by
  rw [Behind,zpow_natCast]
  exact h

theorem zero (m : Rig) (i : ℤ) : Behind m 0 i 0 := ⟨0,.zero,by simp⟩

theorem relax (h : Behind m B i x) (le : B ≤ C) : Behind m C i x := by
  obtain ⟨z,bound,eq⟩ := h
  exact ⟨z,bound.relax le,eq⟩

theorem neg (h : Behind m B i x) : Behind m B i (-x) := by
  obtain ⟨z,bound,rfl⟩ := h
  exact ⟨_,bound.neg,by rw [mul_neg]⟩

theorem add (h : Behind m B i x) (k : Behind m C i y) : Behind m (B+C) i (x+y) := by
  obtain ⟨z,bound,rfl⟩ := h
  obtain ⟨u,next,rfl⟩ := k
  exact ⟨_,bound.add next,by rw [mul_add]⟩

theorem sub (h : Behind m B i x) (k : Behind m C i y) : Behind m (B+C) i (x-y) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem times (h : Behind m B i x) (k : Meter m.place C y) : Behind m (B*C) i (x*y) := by
  obtain ⟨z,bound,rfl⟩ := h
  exact ⟨_,bound.mul k,by rw [mul_assoc]⟩

theorem shift (h : Behind m B i x) (d : ℤ) : Behind m B (d+i) (m.r^d*x) := by
  obtain ⟨z,bound,rfl⟩ := h
  exact ⟨_,bound,by rw [zpow_add₀ m.r_ne,mul_assoc]⟩

theorem shift_cell (h : Behind m B i x) (d : ℤ) :
    Behind m B (digitAt d+i) (m.block^d*x) := by
  rw [m.block_at]
  exact h.shift _

theorem atCost (a : Meter m.place B x) (i : ℤ) : Behind m B i (m.r^i*x) :=
  ⟨_,a,rfl⟩

theorem early (h : Behind m B i x) (le : j ≤ i) : Behind m B j x := by
  obtain ⟨z,bound,rfl⟩ := h
  obtain ⟨n,gap⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr le)
  have price := bound.damp (((Room.fade m).relax (show (1:ℚ)/4 ≤ 1 by norm_num)).power n)
  exact ⟨_,price,by rw [← mul_assoc,← zpow_natCast m.r n,← zpow_add₀ m.r_ne,
    show j+n = i by omega]⟩

theorem unit (m : Rig) (i : ℤ) : Behind m 1 i (m.r^i) := ⟨1,.one,by rw [mul_one]⟩

theorem power (m : Rig) (n : ℕ) : Behind m 1 n (m.r^n) := by
  simpa only [zpow_natCast] using unit m n

theorem sum {α : Type} {s : Finset α} {f : α → ℚ}
    (h : ∀ u ∈ s, Behind m B i (f u)) :
    Behind m (s.card*B) i (∑ u ∈ s, f u) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero m i
  | @insert a s ne ih =>
    rw [Finset.card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Finset.sum_insert ne,add_comm _ B]
    exact (h a (Finset.mem_insert_self ..)).add (ih (fun u mem => h u (Finset.mem_insert_of_mem mem)))

theorem collect {f : ℤ → ℚ} (z : ℤ) (n : ℕ)
    (ok : ∀ t, z ≤ t → t < z+n → Behind m B i (m.block^t*f t)) :
    Behind m (n*B) i (portion m.block f z n) := by
  have cost := sum (s := Finset.range n) (f := fun j => m.block^(z+j)*f (z+j))
    (fun j mem => ok _ (by omega) (by have := Finset.mem_range.mp mem; omega))
  rw [Finset.card_range] at cost
  exact cost

end Behind

end

end Planar.Relay
