import Planar.RelayStencil

/-!
# Every intended activation, including the gate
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

variable (c : Angles g target) (p : Plan g target)

theorem fee (z : ℤ) : Gird.fee (c.design p) z = (c.fire p.grid z:ℚ) := by
  rw [Gird.fee,c.command]

theorem sum_fee (m : Rig) (high : 180*beat ≤ target) :
    Window.writes m.r (c.spelling p) =
      portion m.block c.layout.duty 0 (c.baseAt p.extent) +
        portion m.block (fun z => c.fire p.grid z) 0 (c.baseAt p.extent) := by
  have eq := c.layout.charge m (c.design p) 0 (c.baseAt p.extent)
    (fun _ _ hi => c.design_allowed p high (by rwa [zero_add] at hi))
  rw [Gird.fees,c.cut_zero,zpow_zero,one_mul,funext (c.fee p)] at eq
  exact eq

theorem duty_shift (R : ℚ) {n : ℕ} (pos : 0 < n) :
    portion R c.layout.duty 0 (c.baseAt n) + R^(c.baseAt n) =
      portion R c.layout.duty 1 (c.baseAt n) := by
  have left := portion.succ R c.layout.duty 0 (c.baseAt n)
  have right := portion.append R c.layout.duty 0 (c.baseAt n) 1
  rw [Gird.duty,c.layout_start,lamp.dark (by decide),Int.cast_zero,mul_zero,
    zero_add,zero_add] at left
  rw [← left,right,zero_add,show (1:ℕ) = 0+1 from rfl,portion.succ,portion.zero,Gird.duty,
    c.at_frame pos,lamp.lit rfl,Int.cast_one,mul_one,add_zero,zpow_natCast]

end Angles

namespace Mounted
variable {m : Rig} {c : Angles g target} (a : Mounted c m) (p : Plan g target)

include a

theorem length (pos : 0 < p.extent) :
    (Window.display (c.spelling p)).length+1 = m.plate.frame*p.extent := by
  have len := c.layout.length (c.design p) 0 (c.baseAt p.extent)
  rw [c.cut_zero,zero_add,zero_add,a.finish_cut pos] at len
  rw [Angles.spelling]
  omega

theorem end_cell (n : ℕ) : m.block^(c.baseAt n) = m.r^(m.plate.frame*n) := by
  rw [← zpow_natCast m.block,m.block_at,a.digits,zpow_natCast]

theorem activations (high : 180*beat ≤ target) (pos : 0 < p.extent) :
    Window.activations m (c.spelling p) = Ledger.duties m p.extent +
      Ledger.extra m (c.caravan m p) (m.plate.frame*p.extent) := by
  have paid := portion.total m.block 0 (c.baseAt p.extent) (a.extra p)
    (fun i h => by have := c.short high h; exact ⟨this.1.le,by simpa using this.2⟩)
  rw [Window.activations,c.sum_fee p m high,a.length p pos,paid,← a.end_cell,
    add_right_comm,c.duty_shift _ pos,a.duties]

end Mounted

end

end Planar.Relay
