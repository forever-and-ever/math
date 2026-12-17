import Planar.RelayProposal

/-!
# Uniform bounds on erroneous rows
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

variable (c : Angles g target) {p : Plan g target} {x : Grid g target}
  {z : ℤ} {n : ℕ} {m : Rig}

private theorem ones {ι : Type} [Fintype ι] :
    ∑ _ : ι, (1:ℤ) ≤ (Fintype.card ι:ℤ) := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

theorem intensity (safe : Switched x) (z : ℤ) : |c.fast x z| ≤ Fintype.card (Jet g target) := by
  rw [fast]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have cap (j : Jet g target) :
      |Jet.sign j * c.fire x (z-c.tap j)| ≤ 1 := by
    rcases Jet.unit j with a|a <;> rcases c.fire_bit safe (z-c.tap j) with b|b <;>
      rw [a,b] <;> decide
  exact (Finset.sum_le_sum (fun i _ => cap i)).trans (ones (ι := Jet g target))

theorem cap (high : 180*beat ≤ target) (p : Plan g target) (safe : Switched x)
    {e : ℤ → ℤ} (small : c.ErrorAt e) (z : ℤ) :
    |(c.draft p x e z).ink| ≤ 201+2*Fintype.card (Jet g target) := by
  have bit : Bit (c.lay p.field z) := c.design_bit p high z
  have up := c.intensity safe z
  have down := c.intensity p.switched z
  have extra := small.bound z
  unfold Bit at bit
  rw [draft]
  simp only [exposed]
  rw [abs_le] at up down extra ⊢
  omega

theorem draft_sized (space : Room m) (budget : 4*(202+2*Fintype.card (Jet g target)) ≤ m.radius)
    (high : 180*beat ≤ target) (safe : Switched x) (past : x.Follows p n)
    {e : ℤ → ℤ} (small : c.ErrorAt e) (before : z < c.baseAt (n+1)) :
    Atom.Sized m ((c.layout z).read (c.draft p x e z)) := by
  have cost := abs_le.mp (c.cap high p safe small z)
  have mark : Bit (c.draft p x e z).marker := c.marker_bit p z
  cases eq : c.layout z with
  | button => trivial
  | head | field =>
    change Fits m (c.draft p x e z).ink
    rw [Fits]; omega
  | frame =>
    change Fits m ((c.draft p x e z).ink-1)
    rw [Fits]; omega
  | pair =>
    have off : e z = 0 := of_not_not fun hit => (small.simple z hit).2 eq
    have bit : Bit (c.draft p x e z).ink := by
      simp only [draft,c.pair_known safe past before eq,off,add_zero]
      exact c.design_bit p high z
    exact Tile.sized .pair _ space bit mark

end Angles

end

end Planar.Relay
