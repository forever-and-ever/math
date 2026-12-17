import Planar.RelayRemit

/-!
# The total display of settled windows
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

theorem centre_cost (m : Rig) (z : ℤ) :
    (c.design p z).value m (c.background z) =
      Ledger.delta m (hood m.q) (c.fire p.grid z) (c.lay p.ink z) (c.lay p.flag z) := by
  rw [Tint.value,c.command,Ledger.delta]
  simp only [design,c.field_value,Int.cast_add,add_sub_cancel_left]

theorem print_cost (m : Rig) (high : 180*beat ≤ target) :
    pack m.q (Window.display (c.spelling p)) 0 =
      c.layout.price m (bare ∘ c.background) 0 (c.baseAt p.extent) +
      Ledger.delta m (hood m.q)
        (portion m.block (fun z => c.fire p.grid z) 0 (c.baseAt p.extent))
        (portion m.block (fun z => c.lay p.ink z) 0 (c.baseAt p.extent))
        (portion m.block (fun z => c.lay p.flag z) 0 (c.baseAt p.extent)) := by
  have eq := c.layout.balance m (c.design p) c.background 0 (c.baseAt p.extent) c.tile_allowed
    (fun _ _ hi => c.design_allowed p high (by rwa [zero_add] at hi))
  rw [Gird.price,c.cut_zero,zpow_zero,one_mul,funext (c.centre_cost p m)] at eq
  rw [spelling,eq]
  simp only [Ledger.delta,portion.add,portion.scale]

end Angles

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m) (p : Plan g target)
include a

theorem last_flag (high : 180*beat ≤ target) :
    portion m.block (fun z => c.lay p.flag z) 0 (c.baseAt p.extent) +
      m.r^(m.plate.frame*p.extent) =
        m.r^m.plate.lag * Ledger.extra m (c.caravan m p) (m.plate.frame*p.extent) := by
  have eq := portion.last m.block 0 (c.baseAt p.extent) (a.markers p)
    (fun i h => by have := c.ends high h; exact ⟨this.1.le,by simpa using this.2⟩)
  rw [zero_add,c.markers,c.fire_end,Int.cast_one,mul_one,zpow_natCast,a.end_cell] at eq
  exact eq

theorem printed (high : 180*beat ≤ target) (pos : 0 < p.extent)
    (bed : m.plate.bed = pack m.q c.cloth 0)
    (quick : Convoy.quick m = hood m.q+c.thorns m.block) :
    Window.bits m (c.spelling p) = Ledger.display m (c.caravan m p) p.extent := by
  have charges := portion.total m.block 0 (c.baseAt p.extent) (a.extra p)
    (fun i h => by have := c.short high h; exact ⟨this.1.le,by simpa using this.2⟩)
  have signs := portion.total m.block 0 (c.baseAt p.extent) (a.ink p)
    (fun i h => by have := c.ink_stop high h; exact ⟨this.1.le,by simpa using this.2⟩)
  have right : m.r^(Window.display (c.spelling p)).length = m.r⁻¹*m.r^(m.plate.frame*p.extent) := by
    rw [← a.length p pos,pow_succ',← mul_assoc,inv_mul_cancel₀ m.r_ne,one_mul]
  rw [Window.bits,Tile.extend,c.print_cost p m high,← Rig.r,mul_one,right,
    a.bed bed,charges,signs,← Ledger.combine _ _ _ quick]
  dsimp only [Ledger.delta]
  linear_combination m.r⁻¹ * a.last_flag p high

end Mounted

end

end Planar.Relay
