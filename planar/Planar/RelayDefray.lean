import Planar.RelayVault

/-!
# An exact net account even for rows which fail their tests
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

variable (c : Angles g target) {p : Plan g target} {x : Grid g target} {e : ℤ → ℤ}
  {n l d : ℕ} (m : Rig)

/-- Price of undoing the unconsumed part of the altered writes. -/
def residue (p : Plan g target) (x : Grid g target) (l d : ℕ) :=
  c.pending m p x l d +
    portion m.block (c.change p x) l d * (m.dial.mask-m.plate.taps)

/-- Sum of the adjustments in the comparison cells alone. -/
def errors (e : ℤ → ℤ) (l d : ℕ) :=
  portion m.block (fun z => e z) l d

theorem adjusted (p : Plan g target) (safe : Switched x) (e : ℤ → ℤ) (z : ℤ) :
    (c.draft p x e z).value m (c.background z) =
      (c.design p z).value m (c.background z) +
      (hood m.q*c.change p x z + ((c.fast x z:ℚ)-c.fast p.grid z)) + e z := by
  rw [Tint.value,Tint.value,c.draft_press p safe,c.command]
  simp only [draft,design,change,exposed,Int.cast_add,Int.cast_sub]
  ring

theorem draft_fees (s : c.Section p n l d) (high : 180*beat ≤ target)
    (safe : Switched x) (small : c.ErrorAt e) :
    c.layout.fees m (c.draft p x e) l (d+1) =
    c.layout.fees m (c.design p) l (d+1) + portion m.block (c.change p x) l (d+1) := by
  have before : ∀ j : ℤ, j < (l:ℤ)+↑(d+1:ℕ) → j < c.baseAt p.extent := by
    have := s.last.trans (c.base_mono s.before)
    omega
  have fee (z : ℤ) : Gird.fee (c.draft p x e) z =
      Gird.fee (c.design p) z + c.change p x z := by
    rw [Gird.fee,Gird.fee,c.draft_press p safe,c.command,change]
    ring
  rw [Gird.charge _ _ _ _ _ (fun j _ hi => c.draft_allowed high safe small (before j hi)),
    Gird.charge _ _ _ _ _ (fun j _ hi => c.design_allowed p high (before j hi)),
    funext fee,portion.add,add_assoc]

theorem draft_price (s : c.Section p n l d) (high : 180*beat ≤ target)
    (safe : Switched x) (small : c.ErrorAt e) :
    c.layout.price m (c.draft p x e) l (d+1) =
    c.layout.price m (c.design p) l (d+1) +
      (hood m.q*portion m.block (c.change p x) l (d+1) +
       portion m.block (fun z => (c.fast x z:ℚ)-c.fast p.grid z) l (d+1)) +
      errors m e l (d+1) := by
  have before : ∀ j : ℤ, j < (l:ℤ)+↑(d+1:ℕ) → j < c.baseAt p.extent := by
    have := s.last.trans (c.base_mono s.before)
    omega
  rw [Gird.balance _ _ _ _ _ _ c.tile_allowed (fun j _ hi =>
        c.draft_allowed high safe small (before j hi)),
    Gird.balance _ _ _ _ _ _ c.tile_allowed (fun j _ hi => c.design_allowed p high (before j hi)),
    funext (c.adjusted m p safe e),portion.add,portion.add,portion.add,portion.scale,errors]
  abel

end Angles

namespace Drawing.Built

variable {m : Rig} {c : Angles g target} {B : ℕ} (h : c.drawing.Built B m)
  {p : Plan g target} {x : Grid g target} {n l d : ℕ} {e : ℤ → ℤ}

include h

theorem provisional (s : c.Section p n l d) (high : 180*beat ≤ target)
    (safe : Switched x) (small : c.ErrorAt e) :
    c.layout.net m (c.draft p x e) l (d+1) =
    c.layout.net m (c.design p) l (d+1) + Angles.errors m e l (d+1) -
      c.residue m p x l (d+1) := by
  rw [Gird.net,Gird.net,c.draft_price m s high safe small,c.draft_fees m s high safe small,
    Angles.residue,Angles.pending,h.fast]
  ring

theorem residue_bound (s : c.Section p n l d) (prop : c.Propose p n l (l+(d+1)) x) :
    Behind m (Fintype.card (Jet g target)*(c.lag:ℚ)+(c.width:ℚ)*27) (c.layout.cut (l+(d+1):ℕ))
      (c.residue m p x l (d+1)) :=
  (c.pending_cost prop m).add (h.high_sum s prop.safe)

end Drawing.Built

end

end Planar.Relay
