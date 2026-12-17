import Planar.RelayUnderwrite

/-!
# A fixed cut after the two signal comparisons
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Angles

variable (c : Angles g target)

/-- Stop between the two early comparisons and the first possible
socket. The exact same physical offset is used in every frame. -/
def inset := 30000*c.unit.toNat

/-- The first centre not read in the comparison part of a frame. -/
def port (n : ℕ) := c.baseAt n+c.inset

theorem inset_cast : (c.inset:ℤ) = 30000*c.unit := by
  rw [inset,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg (by have := c.size; omega)]

theorem port_cast (n : ℕ) : (c.port n:ℤ) = n*c.width+30000*c.unit := by
  rw [port,Nat.cast_add,c.base_cast,c.inset_cast]

theorem base_next (n : ℕ) : (c.baseAt (n+1):ℤ) = n*c.width+c.width := by
  rw [base_cast,Nat.cast_succ,add_mul,one_mul]

theorem ordered (n : ℕ) : c.baseAt n < c.port n ∧ c.port n < c.baseAt (n+1) := by
  have span := c.port_cast n
  have len := c.base_next n
  have beginAt := c.base_cast n
  have scale : c.width = 1000000*c.unit := rfl
  have := c.size
  omega

theorem base_mono {i j : ℕ} (le : i ≤ j) : c.baseAt i ≤ c.baseAt j :=
  Nat.mul_le_mul_left _ le

theorem base_lt {i j : ℕ} (lt : i < j) : c.baseAt i < c.baseAt j :=
  Nat.mul_lt_mul_of_pos_left lt c.width_up

theorem socket_at {s : Site g target} {i : ℤ} (h : openAt s i) (n : ℕ) :
    c.port n < c.socket s i n ∧ c.socket s i n < c.baseAt (n+1) := by
  have bound := c.fits h
  have size := c.size
  have scale : c.width = 1000000*c.unit := rfl
  rw [socket,atCell,time,c.base_next,c.port_cast]
  omega

theorem switch_in {z : ℤ} {n : ℕ} (h : c.layout z = .button)
    (start : c.baseAt n ≤ z) (finish : z < c.baseAt (n+1)) :
    ∃ s i, openAt s i ∧ c.socket s i n = z := by
  obtain ⟨s,i,t,allowed,rfl⟩ := c.switch_at h
  rw [base_cast] at start
  rw [base_cast,Nat.cast_succ] at finish
  have window := c.in_frame allowed t
  have left : t < (n:ℤ)+1 := lt_of_not_ge fun late =>
    window.1.not_ge (finish.le.trans (mul_le_mul_of_nonneg_right late c.width_pos.le))
  have right : (n:ℤ) < t+1 := lt_of_not_ge fun past =>
    window.2.not_ge ((mul_le_mul_of_nonneg_right past c.width_pos.le).trans start)
  exact ⟨s,i,allowed,by rw [show t = (n:ℤ) by omega]⟩

theorem port_clear {z : ℤ} {n : ℕ} (start : c.baseAt n ≤ z) (finish : z ≤ c.port n) :
    c.layout z ≠ .button := by
  intro switch
  obtain ⟨s,i,h,rfl⟩ := c.switch_in switch start (by have := c.ordered n; omega)
  exact (c.socket_at h n).1.not_ge finish

theorem signal_at (b : Bool) {i : ℤ} (idx : i = 0 ∨ i = 1) (n : ℕ) :
    c.baseAt n ≤ c.atCell (.track (.signal b) .main) i n ∧
    c.atCell (.track (.signal b) .main) i n < c.port n := by
  have low : c.stripe (.signal false) = 0 := by simp [stripe]
  have echo := c.signal
  unfold Angles.echo at echo
  have col := c.offset_bounds
  have size := c.size
  rw [base_cast,port_cast,atCell,time,main]
  rcases idx with rfl|rfl <;> cases b <;> simp only [zero_mul,one_mul] <;> omega

theorem control_at (b : Bool) (n : ℕ) :
    c.port n < c.atCell (.track (.challenge b) .main) 0 n ∧
    c.atCell (.track (.challenge b) .main) 0 n < c.baseAt (n+1) := by
  have price := c.query_inside b
  have scale : c.width = 1000000*c.unit := rfl
  have size := c.size
  rw [port_cast,base_next,atCell,time]
  omega

theorem trial_at (f : Trial.Field g target) {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ 6)
    (n : ℕ) : c.port n < c.atCell (.test f .plain) i n ∧
      c.atCell (.test f .plain) i n < c.baseAt (n+1) := by
  have price := c.test_inside f lo hi
  have scale : c.width = 1000000*c.unit := rfl
  have size := c.size
  rw [port_cast,base_next,atCell,time]
  omega

end Angles

end

end Planar.Relay
