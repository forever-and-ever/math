import Planar.RelayDry

/-!
# Display of an intended plan up to the gate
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

/-- The legal canvas, also defined beyond the consumed prefix. -/
def design : Canvas :=
  fun z => ⟨decide (c.fire p.grid z = 1),c.lay p.flag z,c.lay p.field z⟩

/-- The actual list of reader windows. The final marker is not
part of it. -/
def spelling := c.layout.row (c.design p) 0 (c.baseAt p.extent)

theorem field_value (z : ℤ) :
    c.lay p.field z = c.background z + c.lay p.ink z := by
  have same : p.field =
      (fun a i _ => Aisle.base a i) + p.ink := rfl
  rw [same,c.lay_add]; rfl

theorem design_bit (high : 180*beat ≤ target) (z : ℤ) : Bit (c.design p z).ink := by
  change Bit (c.lay p.field z)
  rw [lay]
  cases c.locate z with
  | none => exact .inl rfl
  | some v => exact p.legible high v.family v.col v.row

theorem marker_bit (z : ℤ) : Bit (c.design p z).marker := by
  change Bit (c.lay p.flag z)
  rw [lay]
  cases c.locate z with
  | none => exact .inl rfl
  | some v => exact p.flag_bit v.family v.col v.row

theorem command (z : ℤ) :
    lamp ((c.design p z).press = true) = c.fire p.grid z := by
  simp only [design,decide_eq_true_eq]
  exact lamp.recover (c.fire_bit p.switched z)

theorem button_blank {z : ℤ} (slot : c.layout z = .button) :
    c.lay p.flag z = 0 ∧ c.lay p.field z = 0 := by
  obtain ⟨s,i,t,h,rfl⟩ := c.switch_at slot
  rw [socket,c.read _ _ h.narrow,c.read _ _ h.narrow,Plan.field,Plan.ink,Grid.splash_button]
  exact ⟨rfl,rfl⟩

theorem mark_site (high : 180*beat ≤ target) {z : ℤ}
    (hit : c.lay p.flag z ≠ 0) (before : z < c.baseAt p.extent) : c.layout z = .pair := by
  have pos := (c.ends high hit).1
  rw [c.markers] at hit
  obtain ⟨s,i,t,h,eq,on⟩ := c.fired p.switched hit
  have here := (eq_sub_iff_add_eq.mp eq).symm.trans (c.marker_at s i t)
  rw [here,c.here _ h.narrow,if_neg (here.symm ▸ pos.ne')]
  cases s with
  | some => rfl
  | none =>
    have nz : i ≠ 0 := by
      rintro rfl
      have endAt : Trigger.EndPin p t := by
        rw [Plan.grid,Plan.pin_zero,ne_eq,lamp.zero,not_not] at on
        exact on
      have timing : z = c.baseAt p.extent := by
        rw [here,markerFor,Jet.loft,c.first,base_cast,show t+Pace.H = p.extent from endAt]
      exact before.ne timing
    simp [markerFor,Jet.loft,Aisle.tile,nz,show i ∈ pinset from h]

theorem design_allowed (high : 180*beat ≤ target) {z : ℤ}
    (before : z < c.baseAt p.extent) : (c.layout z).Allowed (c.design p z) := by
  by_cases socket : c.layout z = .button
  · rw [socket]
    exact c.button_blank p socket
  have off : (c.design p z).press = false := by
    by_contra ne
    have fire : c.fire p.grid z ≠ 0 := by
      rw [← c.command,lamp.lit (Bool.eq_true_of_not_eq_false ne)]
      decide
    obtain ⟨s,i,t,h,rfl,_⟩ := c.fired p.switched fire
    exact socket (c.label h)
  by_cases pair : c.layout z = .pair
  · rw [pair]; exact off
  have dark : (c.design p z).marker = 0 :=
    of_not_not fun hit => pair (c.mark_site p high hit before)
  cases h : c.layout z with
  | button => exact (socket h).elim
  | pair => exact (pair h).elim
  | _ => exact ⟨off,dark⟩

theorem passing (high : 180*beat ≤ target) : Window.Pass (c.spelling p) := by
  intro w mem
  obtain ⟨z,_,_,rfl⟩ := (Gird.mem _ _).mp mem
  exact Tile.passing _ _ (c.design_bit p high z)

theorem sizes {m : Rig} (space : Room m) (high : 180*beat ≤ target) :
    ∀ w ∈ c.spelling p, Atom.Sized m w.1 := by
  intro w mem
  obtain ⟨z,_,_,rfl⟩ := (Gird.mem _ _).mp mem
  exact Tile.sized _ _ space (c.design_bit p high z) (c.marker_bit p z)

end Angles

end

end Planar.Relay
