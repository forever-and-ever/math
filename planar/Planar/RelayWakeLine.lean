import Planar.RelayOutlay

/-!
# Markers and fast responses at their true cell coordinates
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- Each activation places a marker on the first signal track,
at a pin column or in the activation's own high family. -/
def markerFor (s : Site g target) : Aisle g target :=
  .track (.signal false) (Jet.loft s)

namespace Angles

variable (c : Angles g target)

theorem marker_at (s : Site g target) (i t : ℤ) :
    c.socket s i t + c.lag = c.atCell (markerFor s) i (t+Pace.H) := by
  have zero : c.stripe (.signal false) = 0 := by simp [stripe]
  cases s <;>
    simp only [socket,atCell,button,lag,time,markerFor,Jet.loft,main,high,zero] <;> ring

theorem delay_flag (p : Plan g target) (s : Site g target) {i : ℤ}
    (h : Narrow i) (t : ℤ) :
    c.lay p.flag (c.atCell (markerFor s) i t) =
      c.fire p.grid (c.atCell (markerFor s) i t - c.lag) := by
  have atSource := c.marker_at s i (t-Pace.H)
  rw [sub_add_cancel] at atSource
  rw [← eq_sub_iff_add_eq.mpr atSource,c.fire_eq _ _ h,c.read _ _ h]
  cases s <;> rfl

theorem markers (p : Plan g target) (z : ℤ) :
    c.lay p.flag z = c.fire p.grid (z-c.lag) := by
  by_cases lit : c.fire p.grid (z-c.lag) = 0
  · by_contra diff
    obtain ⟨a,i,t,h,rfl,hit⟩ := c.recover (show c.lay p.flag z ≠ 0 by rwa [lit] at diff)
    have tag : ∃ s, a = markerFor s := by
      cases a with
      | button | test => exact (hit rfl).elim
      | track u d =>
        cases u with
        | challenge => exact (hit rfl).elim
        | signal b =>
          cases b with
          | true => exact (hit rfl).elim
          | false =>
            cases d with
            | main => exact ⟨none,rfl⟩
            | high s => exact ⟨some s,rfl⟩
            | _ => exact (hit rfl).elim
    obtain ⟨s,rfl⟩ := tag
    exact diff (c.delay_flag p s h t)
  · obtain ⟨s,i,t,h,eq,_⟩ := c.fired p.switched lit
    have atMark := (eq_sub_iff_add_eq.mp eq).symm.trans (c.marker_at s i t)
    rw [atMark]
    exact c.delay_flag p s h.narrow _

/-- Sum of fast deliveries other than the two straight challenges. -/
def thorns (R : ℚ) :=
  ∑ k : Hose g target, (Jet.sign (.inr k) : ℚ)*R^(c.tap (.inr k))

theorem spatter {R v : ℚ} (nz : R ≠ 0) (x : Grid g target) (safe : Switched x)
    (h : Weigh R (c.fire x) v) :
    Weigh R (c.lay x.splash) (c.thorns R*v) := by
  rw [funext (c.splash_eq safe),thorns,Finset.sum_mul]
  refine Weigh.sum (a := fun k z => Jet.sign (.inr k)*c.fire x (z-c.tap (.inr k))) ?_
  intro k _
  rw [mul_assoc]
  exact (h.shift nz _).mul _

end Angles

namespace Mounted
variable {m : Rig} {c : Angles g target} (a : Mounted c m) (p : Plan g target)
include a

theorem markers :
    Weigh m.block (c.lay p.flag)
      (m.r^m.plate.lag * Ledger.extra m (c.caravan m p) (m.plate.frame*p.extent)) := by
  rw [funext (c.markers p),← a.high]
  exact (a.extra p).shift m.block_ne _

theorem splash :
    Weigh m.block (c.lay p.grid.splash)
      (c.thorns m.block * Ledger.extra m (c.caravan m p) (m.plate.frame*p.extent)) :=
  c.spatter m.block_ne _ p.switched (a.extra p)

end Mounted

end

end Planar.Relay
