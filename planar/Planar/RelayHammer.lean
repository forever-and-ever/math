import Planar.RelayEtching

/-!
# Exact evaluation of the fast mask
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

theorem pack_fn (q : ℚ) {n : ℕ} (f : Fin n → ℤ) :
    pack q (List.ofFn f) 0 = ∑ i, (q^7)^i.val * f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [List.ofFn_succ,pack,ih,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]

namespace Angles

variable (c : Angles g target)

/-- The full fast polynomial at cell radix R. -/
def quick (R : ℚ) := ∑ j : Jet g target, (Jet.sign j : ℚ) * R^(c.tap j)

theorem tap_price (m : Rig) (j : Jet g target) :
    (∑ i : Fin c.blanks, m.r^25 * (m.r^i.val *
      (if digitAt (c.tap j) = 25+i then (Jet.sign j:ℚ) else 0))) =
    Jet.sign j * m.block^(c.tap j) := by
  have range := c.tap_range j
  let d : Fin c.blanks := ⟨(digitAt (c.tap j)-25).toNat,by omega⟩
  have due : digitAt (c.tap j) = 25+d := by simp only [d]; omega
  rw [Fintype.sum_eq_single d]
  · rw [if_pos due,m.block_at,due,zpow_add₀ m.r_ne,zpow_natCast,
      show m.r^(25:ℤ) = m.r^(25:ℕ) from rfl]
    ring
  · intro i ne
    have miss : digitAt (c.tap j) ≠ 25+i := by
      intro eq
      exact ne (Fin.ext (by omega))
    rw [if_neg miss,mul_zero,mul_zero]

theorem total (m : Rig) : m.r^25 * pack m.q c.taps 0 = c.quick m.block := by
  rw [taps,pack_fn,quick]
  simp only [Int.cast_sum,Int.cast_ite,Int.cast_zero,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => c.tap_price m j

theorem apron (m : Rig) :
    pack m.q ReturnHinge.apron (pack m.q c.taps 0) = hood m.q+c.quick m.block := by
  rw [ReturnHinge.apron,pack_append,pack_zero,Tile.extend,List.length_replicate,hood,
    ← c.total,← mul_assoc,← pow_add]

end Angles

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m)
include a

theorem prompt (b : Bool) :
    m.block^(c.tap (.inl b)) =
      m.r^m.plate.lag*Convoy.advance m*m.block^(c.stripe (.challenge b)) := by
  have eq : c.tap (.inl b) = c.lag + -(Pace.H*c.width) + c.stripe (.challenge b) := by
    rw [Angles.tap,Angles.prompt,Angles.query,Angles.lag]
    abel
  rw [eq,zpow_add₀ m.block_ne,zpow_add₀ m.block_ne,a.retreat,a.high]

theorem straight :
    c.quick m.block = c.thorns m.block - m.r^m.plate.lag*Convoy.advance m*m.plate.challenge := by
  rw [Angles.quick,Fintype.sum_sum_type,Angles.thorns]
  simp only [Jet.sign,Int.cast_one,one_mul,a.prompt,← Finset.mul_sum,a.queries]
  ring

end Mounted

namespace Drawing.Built

variable {m : Rig} {c : Angles g target} {B : ℕ} (h : c.drawing.Built B m)
include h

theorem fast : m.plate.taps = hood m.q + c.quick m.block := by
  rw [h.identity]
  exact c.apron m

theorem quick : Convoy.quick m = hood m.q+c.thorns m.block := by
  rw [Convoy.quick,h.fast,h.mounted.straight]
  ring

end Drawing.Built

end

end Planar.Relay
