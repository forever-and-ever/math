import Planar.RelayRepeat

/-!
# Support and transversality of the physical activations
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

theorem pitch_nontrivial : c.width < c.pitch := by
  have gap := Pace.order
  have size := c.width_pos
  have advance := mul_le_mul_of_nonneg_right (show 1 ≤ Pace.J by omega) size.le
  have drift := c.offset_bounds
  rw [pitch,time]
  omega

theorem in_frame {s : Site g target} {i : ℤ} (h : openAt s i) (t : ℤ) :
    t*c.width < c.socket s i t ∧ c.socket s i t < (t+1)*c.width := by
  have range := c.fits h
  have sz := c.size
  have scale : c.width = 1000000*c.unit := rfl
  rw [socket,atCell,time,add_mul,one_mul]
  omega

theorem label {s : Site g target} {i t : ℤ} (h : openAt s i) :
    c.layout (c.socket s i t) = .button := by
  have either := c.in_frame h t
  have nz : c.socket s i t ≠ 0 := by
    rcases le_or_gt 0 t with later|past
    · exact (lt_of_le_of_lt (mul_nonneg later c.width_pos.le) either.1).ne'
    · exact (lt_of_lt_of_le either.2
        (mul_nonpos_of_nonpos_of_nonneg (by omega) c.width_pos.le)).ne
  rw [socket] at nz
  rw [socket,c.here _ h.narrow,if_neg nz,Aisle.button_iff]
  exact ⟨s,rfl,h⟩

theorem switch_at {z : ℤ} (h : c.layout z = .button) :
    ∃ s i t, openAt s i ∧ c.socket s i t = z := by
  rw [layout] at h
  split at h
  · contradiction
  · rw [recur] at h
    cases eq : c.locate z with
    | none => rw [eq] at h; contradiction
    | some v =>
      obtain ⟨a,i,t,hc⟩ := v
      rw [eq] at h
      obtain ⟨s,rfl,openSite⟩ := Aisle.button_iff.mp (show a.tile i = .button from h)
      exact ⟨s,i,t,openSite,c.locate_eq.mp eq⟩

theorem fire_bit (safe : Switched x) (z : ℤ) : Bit (c.fire x z) := by
  by_cases zero : c.fire x z = 0
  · exact .inl zero
  · obtain ⟨s,i,t,h,rfl,_⟩ := c.fired safe zero
    rw [c.fire_eq x s h.narrow]
    exact safe.bit ..

theorem fire_bound (high : 180*beat ≤ target) {z : ℤ} (hit : c.fire p.grid z ≠ 0) :
    0 < z ∧ z+c.lag ≤ c.baseAt p.extent := by
  obtain ⟨s,i,t,h,rfl,on⟩ := c.fired p.switched hit
  obtain ⟨lo,hi,whereAt⟩ := Plan.range high on
  have inside := c.in_frame h t
  refine ⟨lt_of_le_of_lt (mul_nonneg lo c.width_pos.le) inside.1,?_⟩
  have due := mul_le_mul_of_nonneg_right hi c.width_pos.le
  rw [base_cast,lag]
  obtain ⟨rfl,rfl⟩|wide := whereAt
  · rw [socket,atCell,button,time,zero_mul,add_zero]
    rw [add_mul] at due
    omega
  · have space := mul_le_mul_of_nonneg_right wide c.width_pos.le
    have pos := c.width_pos
    have pins := c.pins
    have sz := c.size
    rw [add_mul,add_mul] at space
    rw [add_mul,one_mul] at inside
    omega

theorem fire_end (p : Plan g target) : c.fire p.grid (c.baseAt p.extent-c.lag) = 1 := by
  have eq : c.socket none 0 (p.extent-Pace.H) = c.baseAt p.extent-c.lag := by
    rw [base_cast,socket,atCell,time,button,lag]
    ring
  rw [← eq,c.fire_eq _ _ centre_col,Plan.grid,Plan.pin_zero,lamp.lit]
  exact sub_add_cancel ..

end Angles

end

end Planar.Relay
