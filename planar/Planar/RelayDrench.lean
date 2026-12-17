import Planar.RelayFlood

/-!
# Physical interference in a provisional row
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

variable (c : Angles g target) {x : Grid g target} {p : Plan g target} {t : ℤ}

/-- Pointwise response of the physical mask after the twenty leading ones. -/
def fast (x : Grid g target) (z : ℤ) :=
  ∑ j : Jet g target, Jet.sign j * c.fire x (z-c.tap j)

theorem showers {α : Type} [Fintype α] (f : α → Sheet g target) (z : ℤ) :
    c.lay (fun a i t => ∑ j, f j a i t) z = ∑ j, c.lay (f j) z := by
  simp only [lay]
  cases c.locate z <;> simp

theorem fast_eq (safe : Switched x) (z : ℤ) :
    c.lay x.spray z = c.fast x z := by
  unfold Grid.spray
  rw [c.showers x.dropAt,fast]
  exact Finset.sum_congr rfl fun j _ => c.delivery safe j z

theorem splash_eq (safe : Switched x) (z : ℤ) :
    c.lay x.splash z = ∑ k : Hose g target,
      Jet.sign (.inr k) * c.fire x (z-c.tap (.inr k)) := by
  unfold Grid.splash
  rw [c.showers (fun k => x.dropAt (.inr k))]
  exact Finset.sum_congr rfl fun _ _ => c.delivery safe _ z

/-- All adjustments for a different choice of optional writes.
Markers are separate. This is the field part alone. -/
def exposed (p : Plan g target) (x : Grid g target) (z : ℤ) :=
  c.lay p.field z + (c.fast x z - c.fast p.grid z)

theorem exposed_eq (safe : Switched x) (p : Plan g target) (a : Aisle g target)
    {i : ℤ} (h : Narrow i) (t : ℤ) :
    c.exposed p x (c.atCell a i t) =
      p.field a i t + (x.spray a i t - p.grid.spray a i t) := by
  rw [exposed,← c.fast_eq safe,← c.fast_eq p.switched,c.read _ _ h,c.read _ _ h,c.read _ _ h]

theorem exposed_plain (safe : Switched x) (p : Plan g target) (f : Trial.Field g target)
    {i : ℤ} (h : Narrow i) (t : ℤ) :
    c.exposed p x (c.atCell (.test f .plain) i t) = Trial.sample x f i t := by
  rw [c.exposed_eq safe p _ h,Grid.spray_test,Grid.spray_test,Plan.field,
    Plan.ink,Aisle.base,Trial.cushion,Grid.test_plain,Grid.test_plain,Trial.sample]
  have dark : p.slow (.test f .plain) i t = 0 := rfl
  rw [dark]
  abel

theorem exposed_challenge (high : 180*beat ≤ target) (past : x.Follows p t)
    (tied : x.Tied t) (b : Bool) :
    c.exposed p x (c.atCell (.track (.challenge b) .main) 0 t) =
      lamp (b = true) + x.check t := by
  rw [c.exposed_eq tied.safe p _ (by unfold Narrow; decide),p.clear high,
    Grid.challenge_delta high past tied]

theorem exposed_signal (past : x.Follows p t) (safe : Switched x)
    (b : Bool) {i : ℤ} (h : Narrow i) :
    c.exposed p x (c.atCell (.track (.signal b) .main) i t) =
      p.field (.track (.signal b) .main) i t := by
  rw [c.exposed_eq safe p _ h,Grid.signal_prior past,sub_self,add_zero]

end Angles

end

end Planar.Relay
