import Planar.RelayMidway

/-!
# Watch positions after a successful comparison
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

open Beam

namespace Angles

variable (c : Angles g target) (m : Rig)

/-- Start, or five digits before the same inset of an even frame.
The digit paid most recently is not part of the free suffix. -/
def sentry : Watch := fun s n x =>
  (s = .band .reflection ∧ n = 0 ∧ x = source m) ∨
    ∃ (p : Plan g target) (i : ℕ) (y : Beam), 0 < i ∧ Standing p i s n ∧
      AtCut m c p (c.port (2*i)) (p.unpaid m i) y ∧ x = fringe m y

end Angles

theorem fringe_apply (m : Rig) (x y : Beam) :
    fringe m (x.apply y) = (fringe m x).apply y := by
  exact ext_eval fun u => by simp only [fringe,spacer,prepend_eval,apply_eval]

theorem Beam.restore (m : Rig) (x : Beam) :
    Beam.after m (x.apply ⟨0,m.Z⁻¹⟩) = x := by
  refine ext_eval fun u => ?_
  rw [Beam.after_eval,apply_eval]
  congr 1
  rw [Beam.eval,zero_add,inv_mul_cancel_left₀ m.clock.nz]

theorem Plan.advance {p : Plan g target} (m : Rig) {i : ℕ} {d : ℤ}
    (paid : p.credit m (i+1) = p.credit m i + m.Z^(i+1)*d) :
    (p.tried m i d).apply ⟨0,m.Z⁻¹⟩ = p.unpaid m (i+1) := by
  rw [tried,unpaid,Beam.apply,Beam.eval,paid,mul_zero,add_zero,pow_succ _ (i+1),
    mul_inv_cancel_right₀ m.clock.nz]

theorem take_step {m : Rig} {c : Angles g target} {p : Plan g target}
    {i n j : ℕ} {s t : Cursor} {d : ℤ} {y : Beam} {gate : Beam → Prop}
    (move : March g s n d t j) (seat : Standing p (i+1) t j)
    (paid : p.credit m (i+1) = p.credit m i + m.Z^(i+1)*d)
    (read : AtCut m c p (c.port (instant i)) (p.tried m i d) y) :
    Panel m (Ahead m g (c.sentry m) s n d) gate false (fringe m y) := by
  have restored := read.apply ⟨0,m.Z⁻¹⟩
  rw [Plan.advance m paid] at restored
  refine .stop ⟨t,j,_,move,.inr ⟨p,i+1,_,Nat.succ_pos _,seat,restored,rfl⟩,?_⟩
  rw [fringe_apply,Beam.restore]

end

end Planar.Relay
