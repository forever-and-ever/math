import Planar.RelayCompassRose

/-!
# Margins inside a frame

Every socket is strictly later than the second signal, and each
private check is later than all sockets in the frame. The start
and end challenges are also strictly interior.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

namespace Angles

variable {g : Scale} {target : ℕ} (c : Angles g target)

/-- Frame index plus a signed phase displacement. -/
def time (t z : ℤ) := t*c.width+z

/-- Delay between successive train positions, in cells. -/
def pitch := c.time Pace.J c.offset

/-- Delay from the end pin to the end. -/
def lag := Pace.H*c.width-c.site none

/-- Second copy of the pulse. -/
def echo := c.stripe (.signal true)

/-- A challenge position. -/
def query (b : Bool) := c.stripe (.challenge b)

/-- Maximum displacement of a working column. -/
theorem offset_bounds : 0 < c.offset ∧ c.offset ≤ c.unit := by
  simpa [offset,dialMark] using c.near none

theorem column {i : ℤ} (bounds : -300 ≤ i ∧ i ≤ 300) :
    -300*c.unit ≤ i*c.offset ∧ i*c.offset ≤ 300*c.unit := by
  have range := c.offset_bounds
  have lo := mul_le_mul_of_nonneg_right bounds.1 range.1.le
  have hi := mul_le_mul_of_nonneg_right bounds.2 range.1.le
  omega

theorem early (w : Wire g target) :
    50000*c.unit < c.site (some (w,false)) ∧ c.site (some (w,false)) ≤ 50001*c.unit :=
  c.near (some (.inl (some (w,false))))

theorem late (w : Wire g target) :
    480000*c.unit < c.site (some (w,true)) ∧ c.site (some (w,true)) ≤ 480001*c.unit :=
  c.near (some (.inl (some (w,true))))

theorem pins :
    150000*c.unit < c.site none ∧ c.site none ≤ 150001*c.unit :=
  c.near (some (.inl none))

theorem sockets (s : Site g target) :
    50000*c.unit < c.site s ∧ c.site s ≤ 480001*c.unit := by
  have low := c.size
  rcases s with _|⟨w,b⟩
  · have k := c.pins; omega
  · cases b with
    | false => have l := c.early w; omega
    | true => have l := c.late w; omega

theorem signal :
    20000*c.unit < c.echo ∧ c.echo ≤ 20001*c.unit := by
  rw [echo,stripe,if_neg (by decide)]
  exact c.near (some (.inr (.inl (.signal true))))

theorem challenge (b : Bool) :
    250000*c.unit < c.query b ∧ c.query b ≤ 250001*c.unit := by
  rw [query,stripe,if_neg (by simp)]
  exact c.near (some (.inr (.inl (.challenge b))))

theorem trial (f : Trial.Field g target) :
    800000*c.unit < c.privateAt f ∧ c.privateAt f ≤ 800001*c.unit :=
  c.near (some (.inr (.inr f)))

theorem rails (u : Stripe) : 0 ≤ c.stripe u ∧ c.stripe u ≤ 250001*c.unit := by
  have sz := c.size
  cases u with
  | signal b =>
    cases b with
    | false => simp [stripe]; omega
    | true =>
      have h := c.signal
      unfold echo at h
      omega
  | challenge b =>
    have h := c.challenge b
    unfold query at h
    omega

/-- All decisions fit between the early comparison and the private checks. -/
theorem fits {s : Site g target} {i : ℤ} (h : openAt s i) :
    49000*c.unit < c.place (.button s) i ∧ c.place (.button s) i < 481000*c.unit := by
  have col : -300 ≤ i ∧ i ≤ 300 := by
    cases s with
    | none => have := Post.range h; omega
    | some _ => rw [openAt] at h; omega
  have tail := c.column col
  have base := c.sockets s
  have sz := c.size
  rw [button]
  omega

/-- The angular displacement of any column relative to a track
is less than one frame, in either direction. -/
theorem tracks (u : Stripe) {i : ℤ} (h : -300 ≤ i ∧ i ≤ 300) :
    -c.width < c.place (.track u .main) i ∧ c.place (.track u .main) i < c.width := by
  have base := c.rails u
  have tail := c.column h
  have sz := c.size
  rw [main,width]
  omega

theorem enough : 0 < c.pitch ∧ c.pitch+2 < c.lag := by
  have up := Pace.order
  have pos := c.offset_bounds
  have base := c.pins
  have sz := c.size
  have room := c.width_pos
  have gain := mul_le_mul_of_nonneg_right (show Pace.J+100 ≤ Pace.H by omega) room.le
  have growth := mul_nonneg Pace.positive.le room.le
  rw [add_mul] at gain
  rw [pitch,time,lag]
  have eq : c.width = 1000000*c.unit := rfl
  omega

theorem not_on_frame : ¬c.width ∣ c.pitch := by
  have h := c.offset_bounds
  have clear : c.offset < c.width := by rw [width]; omega
  rw [pitch,time,dvd_add_right (dvd_mul_left _ _)]
  exact fun d => clear.not_ge (Int.le_of_dvd h.1 d)

end Angles
end

end Planar.Relay
