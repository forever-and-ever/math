import Planar.RelayRetention

/-!
# Nothing in the near future can change a committed packet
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

namespace Pace

variable {a : Packet} {s : Packet.Track} {i t u z : ℤ}

theorem storage_near (mem : i ∈ a.bits s) : jump s-i*J+1 ≤ Plan.horizon := by
  have d := jump_bounds s
  have size := high
  have range := storage mem
  have step := scale (i := -64) (j := i) (by omega)
  have bounds := order
  rw [clipped]
  omega

theorem pins_near (mem : i ∈ a.pins) : H-i*J+1 ≤ Plan.horizon := by
  have size := high
  have range := pin_bounds mem
  have step := scale (i := -64) (j := i) (by omega)
  have bounds := order
  rw [clipped]
  omega

theorem Window.storage_late (w : Window a u z) (mem : i ∈ a.bits s) :
    1 < u-jump s+i*J := by
  have up := order
  have room := jump_bounds s
  have gap : H+100 ≤ 2*J := by decide
  have nonneg : 0 ≤ u := by
    have first := w.start
    have left := margins
    omega
  rcases storage mem with ⟨_,lo,_⟩|⟨late,lo,_⟩
  · have := scale lo
    omega
  · have later := mt w.early.mpr (Bool.eq_false_iff.mp late)
    have := scale lo
    omega

theorem Window.pins_late (w : Window a u z) (mem : i ∈ a.pins) :
    1 < u-H+i*J := by
  have up := order
  have gap : H+100 ≤ 2*J := by decide
  have nonneg : 0 ≤ u := by
    have first := w.start
    have left := margins
    omega
  rcases pin_bounds mem with ⟨_,lo,_⟩|⟨late,lo,_⟩
  · have := scale lo
    omega
  · have later := mt w.early.mpr (Bool.eq_false_iff.mp late)
    have := scale lo
    omega

end Pace

namespace Grid.Retains

variable {p q : Plan g target} {n : ℕ} {t : ℤ} (h : Retains p q n)
include h

theorem promised (high : 180*beat ≤ target) (cut : t ≤ (n:ℤ)+1)
    (i d : ℤ) (f : Packet → List ℤ)
    (near : ∀ a, i ∈ f a → d-i*Pace.J+1 ≤ Plan.horizon)
    (late : ∀ a u z, i ∈ f a → Pace.Window a u z → 1 < u-d+i*Pace.J) :
    p.scatter d (fun a j => lamp (j ∈ f a)) i t =
    q.scatter d (fun a j => lamp (j ∈ f a)) i t := by
  rw [Plan.scatter,Plan.scatter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hit : i ∈ f a
  · have delay := near a hit
    by_cases zero : n = 0
    · have no (r : Plan g target) : ¬r.On (.event a) (t+d-i*Pace.J) := by
        intro on
        have whenAt := late _ _ _ hit (Pace.window high on)
        omega
      rw [lamp.dark (no p),lamp.dark (no q)]
    · rw [h.event zero (show t+d-i*Pace.J ≤ (n:ℤ)+Plan.horizon by omega)]
  · rw [lamp.dark hit,zero_mul,zero_mul]

theorem stash (high : 180*beat ≤ target) (cut : t ≤ (n:ℤ)+1) (s : Packet.Track) (i : ℤ) :
    p.stash s i t = q.stash s i t :=
  h.promised high cut i (Pace.jump s) (fun a => a.bits s)
    (fun _ h => Pace.storage_near h) (fun _ _ _ h w => w.storage_late h)

theorem pins (high : 180*beat ≤ target) (cut : t ≤ (n:ℤ)+1) (i : ℤ) :
    p.headwind i t - p.grid none i t = q.headwind i t - q.grid none i t := by
  by_cases zero : i = 0
  · subst i
    rw [p.headwind_zero,q.headwind_zero]
    abel
  · have same := h.promised high cut i Pace.H Packet.pins
      (fun _ h => Pace.pins_near h) (fun _ _ _ h w => w.pins_late h)
    rw [p.pins,q.pins,same]
    simp [Plan.headwind,runout,lamp,zero]

end Grid.Retains

end

end Planar.Relay
