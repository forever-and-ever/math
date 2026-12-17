import Planar.RelayDrench

/-!
# Physical tests advance the true control prefix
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

/-- Just the private and challenge fields in one physical frame. -/
structure Tested (p : Plan g target) (x : Grid g target) (t : ℤ) : Prop where
  privateFields : ∀ (f : Trial.Field g target) (i : ℤ), 0 ≤ i → i ≤ 6 →
    Bit (c.exposed p x (c.atCell (.test f .plain) i t))
  challenge : ∀ b : Bool, Bit (c.exposed p x (c.atCell (.track (.challenge b) .main) 0 t))

theorem tests (high : 180*beat ≤ target) (safe : Switched x)
    (past : x.Follows p t) : c.Tested p x t ↔ Trial.Tests x t := by
  have fields (f : Trial.Field g target) (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ 6) :=
    c.exposed_plain safe p f (show Narrow i by unfold Narrow; omega) t
  have pair (tie : x.Tied t) : (∀ b : Bool,
      Bit (c.exposed p x (c.atCell (.track (.challenge b) .main) 0 t))) ↔
      Bit (x.check t) ∧ Bit (1+x.check t) := by
    rw [Bool.forall_bool]
    simp [c.exposed_challenge high past tie,lamp]
  constructor
  · intro tested
    have checked : ∀ (f : Trial.Field g target) (i : ℤ), 0 ≤ i → i ≤ 6 →
        Bit (Trial.sample x f i t) := fun f i lo hi => by
      rw [← fields f i lo hi]
      exact tested.privateFields f i lo hi
    have pass : Trial.Pass x t := fun f i lo hi => by
      rw [← Trial.sample_eq]
      exact checked f i lo hi
    obtain ⟨l,r⟩ := (pair (pass.tie safe)).mp tested.challenge
    exact ⟨checked,l,r⟩
  · intro h
    refine ⟨?_,(pair (h.privatePass.tie safe)).mpr ⟨h.lower,h.upper⟩⟩
    intro f i lo hi
    rw [fields f i lo hi]
    exact h.privateFields f i lo hi

/-- Every switched row passing the single-mask tests extends to a
whole plan and retains the view needed at the next arithmetic cut. -/
theorem interlock (high : 180*beat ≤ target) (safe : Switched x)
    {n : ℕ} (past : x.Follows p n) (checked : c.Tested p x n) :
    ∃ q : Plan g target, Grid.Retains p q n ∧ x.Follows q ((n:ℤ)+1) :=
  ((c.tests high safe past).mp checked).extend safe past high

theorem query_inside (b : Bool) :
    240000*c.unit < c.place (.track (.challenge b) .main) 0 ∧
    c.place (.track (.challenge b) .main) 0 < 260000*c.unit := by
  have h := c.challenge b
  have size := c.size
  rw [main,zero_mul,add_zero,← query]
  omega

theorem test_inside (f : Trial.Field g target) {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ 6) :
    790000*c.unit < c.place (.test f .plain) i ∧
    c.place (.test f .plain) i < 810000*c.unit := by
  have shift := c.column (i := i) (by omega)
  have base := c.trial f
  have size := c.size
  rw [plain]
  omega

end Angles

end

end Planar.Relay
