import Planar.RelayFreight

/-!
# Whole-train multipliers and packet excess
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

open MatrixMortality.HeptagonalRelay

namespace Freight

variable {X : ℚ}

theorem multiply (nz : X ≠ 0) (l : Terms) :
    Weigh X (fun i => (l.map fun e => e.2 * sectionBit i e.1).sum)
      (value X l * wheel X) := by
  induction l with
  | nil =>
    rw [value,zero_mul]
    exact Weigh.zero _
  | cons e l ih =>
    obtain ⟨d,a⟩ := e
    have moved : Weigh X (fun i => sectionBit i d) (X^d*wheel X) := by
      simpa only [sectionBit,sub_zero] using (seven X).price.shift nz d
    rw [value,add_mul,show X^d*(a:ℚ)*wheel X = a*(X^d*wheel X) by ring]
    simp only [List.map_cons,List.sum_cons]
    exact (moved.mul a).add ih

theorem charge (nz : X ≠ 0) (a : Packet) (s : Packet.Track) :
    Freight X (wave s a) (a.pay s X) := by
  refine ⟨multiply nz (a.correction s),fun i hit => ?_⟩
  by_contra far
  refine hit (List.sum_eq_zero ?_)
  intro x mem
  obtain ⟨⟨j,c⟩,part,rfl⟩ := List.mem_map.mp mem
  have bound := Pace.columns part
  have off : ¬(0 ≤ i-j ∧ i-j ≤ 6) := by unfold Narrow at far; omega
  exact mul_eq_zero_of_right _ (lamp.dark off)

theorem excess (nz : X ≠ 0) (a : Packet) (s : Packet.Track) :
    Freight X (fun i => lamp (i ∈ a.bits s) - wave s a i)
      (a.stored s X - a.pay s X) :=
  (storage X a s).sub (charge nz a s)

end Freight

end

end Planar.Relay
