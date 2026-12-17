import Planar.RelayVotes

/-!
# All seven activations are checked inside their frames

One test ties each nonmaster at column zero to its projection.
Another compares successive members on opposite sides of a pair.
The shifted tests are zero except for the two exposed ends of the
chain, where their signs are known.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

/-- Slots except for the source of each unshifted master bit. -/
abbrev Copy (g : Scale) (target : ℕ) :=
  {s : Slot g target // ∀ e, s ≠ master e}

variable {g : Scale} {target n : ℕ} {p : Plan g target} {i t : ℤ}
  {x : Grid g target} {s : Slot g target} {w : Wire g target}

namespace Grid

/-- Private copy test, valid at every column. -/
def link (x : Grid g target) (s : Slot g target) (i t : ℤ) :=
  x (some s) i t - x.count false s.1.driver i t

/-- At column i compare activation i+1 with the late copy of activation i. -/
def chain (x : Grid g target) (w : Wire g target) (i t : ℤ) :=
  x (some (w,false)) (i+1) t - x (some (w,true)) i (t-Pace.J)

/-- Agreement of the first members, including the wires used to
pay for impulses and for individual signed taps. -/
structure Tied (x : Grid g target) (t : ℤ) : Prop where
  safe : Switched x
  one : Bit (x.total 0 t)
  copies : ∀ (s : Copy g target) (i : ℤ), 0 ≤ i → i ≤ 6 → x.link s.val i t = 0

theorem Tied.project (h : x.Tied t) (s : Slot g target) :
    x (some s) 0 t = lamp (∃ e ∈ x.ballot t, e ∈ s.1.driver) := by
  by_cases other : ∀ e, s ≠ master e
  · have eq := h.copies ⟨s,other⟩ 0 le_rfl (by decide)
    rw [link,sub_eq_zero,count_eq h.safe ((capacity h.safe t).mp h.one)] at eq
    exact eq
  · obtain ⟨e,he⟩ := not_forall.mp other
    rw [not_not.mp he,master_bit h.safe]
    simp [master,Wire.driver]

theorem Tied.base (h : x.Tied n) (live : x.ballot n = p.fires n) (s : Slot g target) :
    x (some s) 0 n = p.grid (some s) 0 n := by
  rw [h.project,live,p.base,p.sends,p.bank_nat]

end Grid

namespace Plan

theorem link (p : Plan g target) (s : Slot g target) (i t : ℤ) :
    p.grid.link s i t = 0 := by rw [Grid.link,p.projection,sub_self]

theorem chain (p : Plan g target) (w : Wire g target) (t : ℤ) (lo : 0 ≤ i) (hi : i < 6) :
    p.grid.chain w i t = 0 := by
  rw [Grid.chain,grid,grid,sub_eq_zero,lamp.iff,train,train]
  have eq : t-(i+1)*Pace.J = t-Pace.J-i*Pace.J := by ring
  simp only [eq,lo,show 0 ≤ i+1 by omega,show i+1 ≤ 6 by omega,hi.le,true_and]

/-- No previous member appears at column −1. -/
theorem chain_left (p : Plan g target) (w : Wire g target) (t : ℤ) :
    Bit (p.grid.chain w (-1) t) := by
  rw [Grid.chain,p.switched.off (some (w,true)) (-1) (t-Pace.J) (by simp [openAt]),sub_zero]
  exact p.switched.bit ..

/-- No next member appears at column 6. -/
theorem chain_right (p : Plan g target) (w : Wire g target) (t : ℤ) :
    Bit (1+p.grid.chain w 6 t) := by
  have bit := p.switched.bit (some (w,true)) 6 (t-Pace.J)
  have off : p.grid (some (w,false)) (6+1) t = 0 := p.switched.off _ _ _ (by
    change ¬ (0 ≤ (6+1:ℤ) ∧ _)
    omega)
  rw [Grid.chain,off]
  unfold Bit at bit ⊢
  omega

end Plan

namespace Grid

theorem Tied.link (h : x.Tied t) (s : Slot g target) (lo : 0 ≤ i) (hi : i ≤ 6) :
    x.link s i t = 0 := by
  by_cases other : ∀ e, s ≠ master e
  · exact h.copies ⟨s,other⟩ i lo hi
  · obtain ⟨e,ne⟩ := not_forall.mp other
    rw [not_not.mp ne]
    simp [Grid.link,count,master,Wire.driver,lamp,eq_comm]

/-- If the record has been extended to the current frame, the
comparisons force every ordinary activation in the frame. -/
theorem forced (h : x.Tied n) (prior : x.Follows p n)
    (live : x.ballot n = p.fires n) (links : ∀ w i, 0 ≤ i → i < 6 → x.chain w i n = 0)
    (s : Slot g target) (i : ℤ) :
    x (some s) i n = p.grid (some s) i n := by
  by_cases valid : 0 ≤ i ∧ i ≤ 6
  · obtain ⟨w,b⟩ := s
    by_cases z : i = 0
    · subst i; exact h.base live _
    · have shift (y : Grid g target) (test : y.link (w,true) i n = 0)
          (other : y.link (w,false) i n = 0) :
          y (some (w,true)) i n = y (some (w,false)) i n := by
        rw [link,sub_eq_zero] at test other
        exact test.trans other.symm
      have next := links w (i-1) (by omega) (by omega)
      have want := p.chain w n (i := i-1) (by omega) (by omega)
      rw [chain,sub_add_cancel,prior _ _ (n-Pace.J) (by have := Pace.positive; omega),sub_eq_zero] at next
      rw [chain,sub_add_cancel,sub_eq_zero] at want
      have same : x (some (w,false)) i n = p.grid (some (w,false)) i n := next.trans want.symm
      cases b with
      | false => exact same
      | true =>
        exact (shift x (h.link _ valid.1 valid.2) (h.link _ valid.1 valid.2)).trans
          (same.trans (shift p.grid (p.link ..) (p.link ..)).symm)
  · rw [h.safe.off (some s) i n valid,p.switched.off (some s) i n valid]

end Grid
end

end Planar.Relay
