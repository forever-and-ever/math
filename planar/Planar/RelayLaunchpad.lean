import Planar.RelayToll

/-!
# The complete launch panel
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

/-- The launch has no tick exit. -/
def Ignition (m : Rig) (g : Scale) (l : ℕ) (y : Beam) :=
  Shield m (fun _ => False) (fun z => z = Beam.fixed (-m.Z^(seed g))) l y

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

variable (high : 180*beat ≤ target) {n : ℕ} {y : Beam}
include high

theorem spurious {p : Plan g target} (pos : 0 < n) (early : n ≤ Pace.J.toNat)
    (wrong : p ≠ .launch) (read : AtCut m c p (c.baseAt n) (embark m) y) :
    Ignition m g (c.baseAt n) y := by
  have up := Pace.positive
  induction early using Nat.decreasingInduction generalizing p y with
  | self =>
    have eq : (Pace.J.toNat:ℤ) = Pace.J := Int.toNat_of_nonneg up.le
    refine h.traverse high (p.through high eq.le) read (h.mismatch high eq.le wrong) ?_
    exact fun _ hit => ((toll_eq _).mp hit eq).elim
  | of_succ n le ih =>
    have bound : (n:ℤ) ≤ Pace.J := by omega
    refine h.traverse high (p.through high bound) read (h.mismatch high bound wrong) ?_
    intro _ _ q keep t cut
    exact ih (by omega) (mt (keep.launch pos).mpr wrong) cut

theorem ignition (pos : 0 < n) (le : n ≤ 200*spanBeat)
    (read : AtCut m c .launch (c.baseAt n) (embark m) y) :
    Ignition m g (c.baseAt n) y := by
  induction le using Nat.decreasingInduction generalizing y with
  | self =>
    refine h.harbor high (p := .launch) read ?_ h.seed_fare rfl
    intro u
    rw [embark,fixed_eval,Plan.prediction,Plan.extent,fixed_eval,spanBeat,
      show m.plate.frame*(200*(2*beat)) = 2*m.plate.frame*(200*beat) by ring,
      m.period,pow_add]
    ring
  | of_succ n le ih =>
    refine h.crossing high le le_rfl (c.ordered n).1.le read (launch_late g target m le) ?_
    intro q keep t cut
    have eq := (keep.launch pos).mp rfl
    subst q
    exact ih (by omega) cut

theorem launch_panel :
    Panel m (fun _ => False) (fun z => z = Beam.fixed (-m.Z^(seed g))) true
      (Beam.fixed (input m.dial (1+m.dial.edge))) := by
  have line := AtCut.initial m c (Plan.launch : Plan g target) (embark m)
  have eq : (source m).apply (embark m) = Beam.fixed (input m.dial (1+m.dial.edge)) := by
    exact ext_eval fun u => by rw [apply_eval,source_eval,embark,fixed_eval,fixed_eval]
  rw [eq] at line
  have one : 1 ≤ 200*spanBeat := by decide
  refine (h.crossing high (n := 0) (p := .launch) one le_rfl (c.ordered 0).1.le line
    (launch_late g target m one) ?_).panel
  intro q _ t cut
  by_cases actual : q = .launch
  · subst q
    exact h.ignition high (by decide) one cut
  · exact h.spurious high (by decide) (by have := Pace.positive; omega) actual cut

end Drawing.Built

end

end Planar.Relay
