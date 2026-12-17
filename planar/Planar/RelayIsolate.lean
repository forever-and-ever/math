import Planar.RelayCoupling

/-!
# Single-column impulses

At every overlap the two trains read the same call at exactly the
same time. The only nonzero columns are the anchor and the spare.
This identity also supplies the late forecast to a provisional row,
which can see only firings from earlier frames.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

/-- The column of the unit left over by isolating an impulse. -/
def Trigger.spare (r : Trigger) : ℤ := if r.front then 7 else -7

/-- A train whose first member is in column j. -/
def sectionBit (i j : ℤ) := lamp (0 ≤ i-j ∧ i-j ≤ 6)

theorem Trigger.cut (r : Trigger) (i : ℤ) :
    sectionBit i (r.column false) - sectionBit i (r.column true) =
    lamp (i = 0) - lamp (i = r.spare) := by
  cases eq : r.front <;>
    simp [sectionBit,column,spare,eq,lamp] <;> split_ifs <;> omega

theorem Trigger.spare_range (r : Trigger) : r.spare = 7 ∨ r.spare = -7 := by
  rw [spare]; split <;> simp

/-- Both halves use the early member of a separate pair. -/
def probe (r : Trigger) (b : Bool) {g : Scale} {target : ℕ} : Slot g target :=
  (.probe r b,false)

namespace Grid

/-- One signed input before applying its polarity. -/
def half {g : Scale} {target : ℕ} (x : Grid g target) (r : Trigger) (b : Bool) (i t : ℤ) :=
  x (some (probe r b)) (i-r.column b) (t-r.delay)

/-- Net contribution to the private field. -/
def impulse {g : Scale} {target : ℕ} (x : Grid g target) (r : Trigger) (i t : ℤ) :=
  x.half r false i t - x.half r true i t

end Grid

variable {g : Scale} {target n : ℕ} {p : Plan g target} {t : ℤ}
  {x : Grid g target}

namespace Plan

theorem half (p : Plan g target) (high : 180*beat ≤ target) (r : Trigger)
    (b : Bool) (i t : ℤ) :
    p.grid.half r b i t = sectionBit i (r.column b) * lamp (Trigger.On p r (t-i*Pace.J)) := by
  rw [Grid.half,probe,grid,train]
  change lamp (0 ≤ i-r.column b ∧ i-r.column b ≤ 6 ∧
    p.Sends (r.driver b) (t-r.delay-(i-r.column b)*Pace.J)) = _
  rw [Trigger.correct high,Trigger.phase,show t-r.delay-(i-r.column b)*Pace.J +
    (r.delay-r.column b*Pace.J) = t-i*Pace.J by ring,← and_assoc,lamp.select]
  rfl

theorem impulse (p : Plan g target) (high : 180*beat ≤ target) (r : Trigger) (i t : ℤ) :
    p.grid.impulse r i t =
    (lamp (i = 0)-lamp (i = r.spare))*lamp (Trigger.On p r (t-i*Pace.J)) := by
  rw [Grid.impulse,p.half high,p.half high,← sub_mul,Trigger.cut]

theorem impulse_zero (p : Plan g target) (high : 180*beat ≤ target) (r : Trigger) (t : ℤ) :
    p.grid.impulse r 0 t = lamp (Trigger.On p r t) := by
  have ne : 0 ≠ r.spare := by have := r.spare_range; omega
  rw [p.impulse high,lamp.lit rfl,lamp.dark ne,sub_zero,one_mul,zero_mul,sub_zero]

end Plan

namespace Grid

/-- No future data can alter the late forecast. -/
theorem close (high : 180*beat ≤ target) (prior : x.Follows p t) :
    x.impulse .close 0 t = lamp (Trigger.On p .close t) := by
  have pos : 0 < Trigger.close.delay := by decide
  have early : t-Trigger.close.delay < t := by omega
  rw [← p.impulse_zero high,impulse,impulse,half,half,half,half,prior _ _ _ early,
    prior _ _ _ early]

/-- At startup this contribution is exactly the current start sum. -/
theorem wake (high : 180*beat ≤ target) (h : x.Tied t) : x.impulse .wake 0 t = lamp (Plan.Ignites (x.ballot t)) := by
  have off := h.safe.off (some (probe .wake true)) (-1) t (by simp [openAt])
  change x (some (probe .wake false)) (0-0) (t-0) -
    x (some (probe .wake true)) (0-1) (t-0) = _
  rw [sub_zero,sub_zero,zero_sub,off,sub_zero,h.project,lamp.iff]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  change (∃ s, Trigger.wake.takes s ∧ e ∈ Plan.feed s (Trigger.wake.credit false)) ↔ _
  have eq : Trigger.wake.credit false = 0 := by simp [Trigger.credit,Trigger.phase,
    Trigger.anchor,Trigger.column,Trigger.front,Trigger.delay]
  rw [eq]
  constructor
  · rintro ⟨s,hit,a,i,here,goal⟩
    cases s <;> simp only [Trigger.takes] at hit
    exact here.begins.mpr (by obtain ⟨_,z⟩ := goal; omega)
  · intro start
    obtain ⟨a,i,here⟩ := Plan.witness e
    have zero := here.begins.mp start
    exact ⟨.begin,trivial,a,i,here,here.active.notShort high,by omega⟩

end Grid
end

end Planar.Relay
