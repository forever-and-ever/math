import Planar.RelayShear

/-!
# Absolute bounds on all unapplied fast terms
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

namespace Angles

variable (c : Angles g target) {m : Rig} {p : Plan g target} {x : Grid g target}
  {n l d : ℕ}

/-- Sum of newly issued fast responses minus the terms already paid. -/
def pending (m : Rig) (p : Plan g target) (x : Grid g target) (l d : ℕ) :=
  c.quick m.block * portion m.block (c.change p x) l d -
    portion m.block (fun z => (c.fast x z:ℚ) - c.fast p.grid z) l d

theorem pending_eq (prop : c.Propose p n l (l+d) x) (m : Rig) :
    c.pending m p x l d = ∑ j : Jet g target,
      (Jet.sign j : ℚ) * portion m.block (fun z => c.change p x (z-c.tap j))
        (l+d:ℕ) (c.tap j).toNat := by
  have support : ∀ i : ℤ, i < l ∨ (l:ℤ)+d ≤ i → c.change p x i = 0 :=
    fun i away => by rw [change,prop.away i (by omega),sub_self]
  rw [pending,quick,Finset.sum_mul,funext (c.changed p x),
    portion.sum _ (fun j i => (Jet.sign j:ℚ) * c.change p x (i-c.tap j)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,portion.scale,← mul_sub,portion.spill m.block_ne _ _ _ (by
    have := c.bounds j
    omega) support,Nat.cast_add]

theorem pending_cost (prop : c.Propose p n l (l+d) x) (m : Rig) :
    Behind m (Fintype.card (Jet g target)*(c.lag:ℚ)) (c.layout.cut (l+d:ℕ)) (c.pending m p x l d) := by
  rw [c.pending_eq prop,← Finset.card_univ]
  refine Behind.sum fun j _ => ?_
  have delay := c.bounds j
  have left : 0 ≤ c.tap j := by omega
  have bound : ((c.tap j).toNat:ℚ)*1 ≤ (c.lag:ℚ) := by
    rw [mul_one,← Int.cast_natCast,Int.toNat_of_nonneg left]
    exact_mod_cast delay.2.le
  have h : Behind m ((c.tap j).toNat*1) (c.layout.cut (l+d:ℕ))
      (portion m.block (fun z => c.change p x (z-c.tap j)) (l+d:ℕ) (c.tap j).toNat) := by
    refine Behind.collect _ _ ?_
    intro i start _
    rw [m.block_at]
    refine (Behind.atCost (c.change_small p x m prop.safe _) (digitAt i)).early ?_
    rw [Gird.cut]
    have high := mul_le_mul_of_nonneg_left start (show (0:ℤ) ≤ stride by simp)
    unfold digitAt
    omega
  rcases Jet.unit j with plus|minus
  · rw [plus,Int.cast_one,one_mul]
    exact h.relax bound
  · rw [minus,Int.cast_neg,Int.cast_one,neg_one_mul]
    exact h.neg.relax bound

end Angles

end

end Planar.Relay
