import Planar.RelayWire

/-!
# Projecting a one-hot row

The edge variables on either side of a correct pair read the same
set. A projection is a sum of unit signals, not an extra assumption
that the graph is deterministic.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target n : ℕ} {p : Plan g target} {i t : ℤ}
  {x : Grid g target} {v : Wire g target} {b : Bool}

/-- Signed frames outside the active period have no live edges. -/
def Plan.bank (p : Plan g target) (t : ℤ) : Set (Plan.Record g target) :=
  {e | ∃ n : ℕ, t = n ∧ p.Uses n e}

theorem Plan.single (p : Plan g target) (t : ℤ) : (p.bank t).Subsingleton := by
  rintro e ⟨i,eq,h⟩ f ⟨j,line,w⟩
  have same : j = i := by omega
  subst j
  exact h.unique w

theorem Plan.bank_nat (p : Plan g target) (n : ℕ) : p.bank n = p.fires n := by
  ext e
  constructor
  · rintro ⟨j,eq,h⟩
    have same : j = n := by omega
    exact same ▸ h
  · exact fun h => ⟨n,rfl,h⟩

theorem Plan.bank_neg (p : Plan g target) (neg : t < 0) : p.bank t = ∅ := by
  ext
  exact iff_of_false (fun ⟨_,eq,_⟩ => by omega) id

theorem Plan.sends (p : Plan g target) (f : Driver g target) (t : ℤ) :
    p.Sends f t ↔ ∃ e ∈ p.bank t, e ∈ f := by
  constructor
  · rintro ⟨j,eq,e,mem,h⟩
    exact ⟨e,⟨j,eq,mem⟩,h⟩
  · rintro ⟨e,⟨j,eq,mem⟩,h⟩
    exact ⟨j,eq,e,mem,h⟩

theorem Plan.edge (p : Plan g target) (e : Plan.Record g target) (t : ℤ) :
    p.Sends (Wire.edge e).driver t ↔ e ∈ p.bank t := by
  simp [sends,Wire.driver]

theorem Plan.base (p : Plan g target) (s : Slot g target) (t : ℤ) :
    p.grid (some s) 0 t = lamp (p.Sends s.1.driver t) := by
  simp [grid,train]

namespace Grid

/-- The set selected at the unshifted master slots. -/
def ballot (x : Grid g target) (t : ℤ) : Set (Plan.Record g target) :=
  {e | x (some (master e)) 0 t = 1}

/-- Subset sum at column i, frame t. -/
def count (x : Grid g target) (b : Bool) (f : Driver g target) (i t : ℤ) :=
  ∑ e, x (some (.edge e,b)) i t * lamp (e ∈ f)

/-- Total over all the edge masters, for checking capacity. -/
def total (x : Grid g target) (i t : ℤ) :=
  ∑ e, x (some (master e)) i t

theorem master_bit (h : Switched x) (t : ℤ) (e : Plan.Record g target) :
    x (some (master e)) 0 t = lamp (e ∈ x.ballot t) :=
  (lamp.recover (h.bit _ _ _)).symm

theorem capacity (h : Switched x) (t : ℤ) :
    Bit (x.total 0 t) ↔ (x.ballot t).Subsingleton := by
  simp only [total,master_bit h,lamp.total]

theorem count_eq (h : Switched x) (small : (x.ballot t).Subsingleton) (f : Driver g target) :
    x.count false f 0 t = lamp (∃ e ∈ x.ballot t, e ∈ f) := by
  change ∑ e, x (some (master e)) 0 t * lamp (e ∈ f) = _
  simp only [master_bit h]
  exact lamp.subset small f

end Grid

namespace Plan

theorem ballot (p : Plan g target) (t : ℤ) : p.grid.ballot t = p.bank t := by
  ext e
  change p.grid (some (master e)) 0 t = 1 ↔ _
  rw [p.base,lamp.one]
  exact p.edge e t

theorem count (p : Plan g target) (f : Driver g target) (b : Bool)
    (lo : 0 ≤ i) (hi : i ≤ 6) (t : ℤ) :
    p.grid.count b f i t = lamp (p.Sends f (t-i*Pace.J)) := by
  rw [Grid.count,p.sends]
  simp only [grid,train,lo,hi,true_and,p.edge]
  exact lamp.subset (p.single _) _

theorem projection (p : Plan g target) (s : Slot g target) (i t : ℤ) :
    p.grid.count false s.1.driver i t = p.grid (some s) i t := by
  by_cases valid : 0 ≤ i ∧ i ≤ 6
  · rw [count p _ _ valid.1 valid.2,grid,train]
    simp only [valid.1,valid.2,true_and]
  · have off (v : Slot g target) : p.grid (some v) i t = 0 := p.switched.off _ _ _ valid
    simp [Grid.count,off]

theorem total (p : Plan g target) (i t : ℤ) : Bit (p.grid.total i t) := by
  by_cases valid : 0 ≤ i ∧ i ≤ 6
  · simp only [Grid.total,master,grid,train,valid.1,valid.2,true_and,p.edge,lamp.total]
    exact p.single _
  · have off (v : Slot g target) : p.grid (some v) i t = 0 := p.switched.off _ _ _ valid
    simp [Grid.total,off,Bit]

end Plan
end

end Planar.Relay
