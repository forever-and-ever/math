import Planar.RelayMirror

/-!
# Exact value of both signed comparisons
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

namespace Mounted

variable {m : Rig} {c : Angles g target} (h : Mounted c m)
include h

theorem eyes (n : ℕ) (i : ℤ) : Weigh m.block (c.eyes n i)
    (m.plate.twin*m.r^(m.plate.frame*n)*m.block^(i*c.offset)) := by
  have price (b : Bool) :
      m.block^(c.eye n i b) =
        m.block^(c.stripe (.signal b))*m.r^(m.plate.frame*n)*m.block^(i*c.offset) := by
    rw [Angles.eye,Angles.atCell,Angles.time,c.main,← add_assoc,zpow_add₀ m.block_ne,
      zpow_add₀ m.block_ne,h.time,mul_comm (m.r^_)]
  have w := (Weigh.lamp_at m.block (c.eye n i false)).add
    (Weigh.lamp_at m.block (c.eye n i true))
  have line := h.twins
  rw [Fintype.sum_bool] at line
  rw [price,price,add_comm,← add_mul,← add_mul,line] at w
  exact w

theorem flaw (n : ℕ) (a b : ℤ) : Weigh m.block (c.flaw n a b)
    (m.plate.twin*m.r^(m.plate.frame*n)*(a+b*m.block^c.offset)) := by
  have w := ((h.eyes n 0).mul a).add ((h.eyes n 1).mul b)
  rw [zero_mul,zpow_zero,one_mul] at w
  convert w using 1
  · rfl
  · ring

theorem difference {n w : ℕ} (endAt : c.baseAt n+w = c.port n) (a b : ℤ) :
    Angles.errors m (c.flaw n a b) (c.baseAt n) w =
      m.plate.twin*m.r^(m.plate.frame*n)*(a+b*m.block^c.offset) := by
  refine portion.total _ _ _ (h.flaw n a b) ?_
  intro i nz
  obtain ⟨d,j,s,rfl⟩ := c.located nz
  rw [Angles.eye]
  have := c.signal_at d s n
  omega

theorem shifted {n : ℕ} (eq : (n:ℤ) = Pace.J) :
    m.r^(m.plate.frame*n)*m.block^c.offset = m.plate.x := by
  rw [← h.time,← zpow_add₀ m.block_ne,eq]
  exact h.horizontal

end Mounted

end

end Planar.Relay
