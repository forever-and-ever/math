import Planar.RelayFlotilla

/-!
# Placing a polynomial on one family of cells
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- Columns, then frames, on one family. -/
abbrev Fabric := ℤ → ℤ → ℤ

/-- One Laurent polynomial at its nominal start frame. -/
def runout (f : ℤ → ℤ) (u : ℤ) : Fabric :=
  fun i t => f i * lamp (t = u+i*Pace.J)

namespace Angles

variable (c : Angles g target) (a : Aisle g target)

/-- Put a single two-dimensional array on the line. -/
def layer (f : Fabric) :=
  c.lay (fun b i t => if b = a then f i t else 0)

theorem layer_at (f : Fabric) (b : Aisle g target) {i : ℤ} (hi : Narrow i) (t : ℤ) :
    c.layer a f (c.atCell b i t) = if b = a then f i t else 0 := by
  rw [layer,c.read _ _ hi]

theorem layer_price {R v : ℚ} (nz : R ≠ 0) {f : ℤ → ℤ}
    (cost : Freight (R^c.pitch) f v) (u : ℤ) :
    Weigh R (c.layer a (runout f u)) (R^(c.atCell a 0 u) * v) := by
  obtain ⟨⟨s,cover,eq⟩,narrow⟩ := cost
  let placeAt := fun i => c.atCell a i (u+i*Pace.J)
  have position (i : ℤ) : placeAt i = c.atCell a 0 u + c.pitch*i := by
    unfold placeAt atCell time pitch
    have step : c.place a i = c.place a 0 + i*c.offset := by
      cases a with
      | button s => simp [button]
      | track w d => simp [track]
      | test w d => simp [test]
    rw [step,time]
    ring
  have inject : Function.Injective placeAt := by
    intro i j same
    rw [position,position] at same
    exact mul_left_cancel₀ c.enough.1.ne' (add_left_cancel same)
  let cells := s.filter Narrow
  refine ⟨cells.image placeAt,?_,?_⟩
  · intro z nonzero
    obtain ⟨b,i,t,hi,here,nz'⟩ := c.recover nonzero
    by_cases same : b = a
    · rw [if_pos same,runout] at nz'
      have occupied := left_ne_zero_of_mul nz'
      have whenAt : t = u+i*Pace.J := of_not_not fun ne =>
        right_ne_zero_of_mul nz' (lamp.dark ne)
      rw [same,whenAt] at here
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨cover i occupied,hi⟩,here⟩
    · exact (nz' (if_neg same)).elim
  · have value : ∑ i ∈ cells, (R^c.pitch)^i*f i = v :=
      (show Weigh (R^c.pitch) f v from ⟨s,cover,eq⟩).total
        (fun i h => Finset.mem_filter.mpr ⟨cover i h,narrow i h⟩)
    rw [Finset.sum_image inject.injOn,← value,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i mem => ?_
    have hi := (Finset.mem_filter.mp mem).2
    have read : c.layer a (runout f u) (placeAt i) = f i := by
      unfold placeAt
      rw [c.layer_at a _ _ hi,if_pos rfl,runout,lamp.lit rfl,mul_one]
    rw [read,position,zpow_add₀ nz,zpow_mul,mul_assoc]

theorem layer_add (f h : Fabric) (z : ℤ) :
    c.layer a (fun i t => f i t + h i t) z = c.layer a f z + c.layer a h z := by
  simp only [layer,lay]
  cases c.locate z with
  | none => simp
  | some v => by_cases eq : v.family = a <;> simp [eq]

theorem layer_sub (f h : Fabric) (z : ℤ) :
    c.layer a (fun i t => f i t - h i t) z = c.layer a f z - c.layer a h z := by
  simp only [layer,lay]
  cases c.locate z with
  | none => simp
  | some v => by_cases eq : v.family = a <;> simp [eq]

theorem layer_list {α : Type} (f : α → Fabric) (l : List α) (z : ℤ) :
    c.layer a (fun i t => (l.map fun j => f j i t).sum) z =
      (l.map fun j => c.layer a (f j) z).sum := by
  simp only [layer,lay]
  cases c.locate z with
  | none => simp
  | some v => by_cases eq : v.family = a <;> simp [eq]

end Angles

end

end Planar.Relay
