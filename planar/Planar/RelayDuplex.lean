import Planar.RelayWakeLine

/-!
# Summing the two copies of every signal and challenge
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

/-- A contribution replicated on a pair of tracks. -/
def mirror (u : Bool → Stripe) (d : Drift g target) (f : Fabric) (z : ℤ) :=
  ∑ b, c.layer (.track (u b) d) f z

/-- Main signal contributions after removal of the fast part. -/
def pulses (p : Plan g target) : Fabric :=
  fun i t => p.stash .signal i t - p.earn .signal i t - p.debit i t

/-- Main challenges after removal of the fast part. -/
def checks (p : Plan g target) : Fabric :=
  fun i t => p.stash .before i t - p.earn .before i t +
    (p.stash .after i t - p.earn .after i t) + p.headwind i t

/-- All four main strips. -/
def central (p : Plan g target) (z : ℤ) :=
  c.mirror .signal .main (pulses p) z + c.mirror .challenge .main (checks p) z

/-- All four high strips for one ordinary slot. -/
def lifted (p : Plan g target) (s : Slot g target) (z : ℤ) :=
  c.mirror .signal (.high s) (p.chirp s) z + c.mirror .challenge (.high s) (p.streak s) z

theorem slow_eq (p : Plan g target) (z : ℤ) :
    c.lay p.slow z = c.central p z + ∑ s, c.lifted p s z := by
  simp only [central,mirror,lifted,layer,lay]
  cases c.locate z with
  | none => simp
  | some v =>
    obtain ⟨a,i,t,_⟩ := v
    cases a with
    | button | test => simp [Plan.slow]
    | track u d =>
      cases d <;> cases u <;> simp [Plan.slow,pulses,checks,ite_and]

theorem copies {R v : ℚ} {u : Bool → Stripe} {d : Drift g target} {f : Fabric}
    (payment : ∀ b, Weigh R (c.layer (.track (u b) d) f) (R^(c.stripe (u b))*v)) :
    Weigh R (c.mirror u d f) ((∑ b, R^(c.stripe (u b)))*v) := by
  rw [Finset.sum_mul]
  exact Weigh.sum (a := fun b => c.layer (.track (u b) d) f) (fun b _ => payment b)

end Angles

namespace Mounted

variable {m : Rig} {c : Angles g target} (a : Mounted c m)
include a

theorem quad {d : Drift g target} {f h : Fabric} {v w : ℚ}
    (sig : ∀ b, Weigh m.block (c.layer (.track (.signal b) d) f)
      (m.block^(c.stripe (.signal b))*v))
    (check : ∀ b, Weigh m.block (c.layer (.track (.challenge b) d) h)
      (m.block^(c.stripe (.challenge b))*w)) :
    Weigh m.block (fun z => c.mirror .signal d f z + c.mirror .challenge d h z)
      (m.plate.twin*v - m.plate.challenge*w) := by
  have signals := c.copies (u := .signal) sig
  have queries := c.copies (u := .challenge) check
  rw [a.twins] at signals
  rw [a.queries,neg_mul] at queries
  rw [sub_eq_add_neg]
  exact signals.add queries

end Mounted

end

end Planar.Relay
