import Planar.RelayAtlas

/-!
# One signed mask, including every unintended destination
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Switched

variable {x : Grid g target} {s : Site g target} {i t : ℤ}

theorem openSite (h : Switched x) (hit : x s i t ≠ 0) : openAt s i :=
  of_not_not fun bad => hit (h.off _ _ _ bad)

end Switched

theorem openAt.narrow {s : Site g target} {i : ℤ} (h : openAt s i) : Narrow i := by
  have := lanes h
  unfold Narrow
  omega

theorem openAt.reached {s : Site g target} {i : ℤ} (h : openAt s i)
    (j : Jet g target) : Narrow (i+Jet.column j) := by
  have := lanes h
  have := Jet.margins j
  unfold Narrow
  omega

/-- The command sheet is dark at all output fields. -/
def Grid.commands (x : Grid g target) : Sheet g target
  | .button s => x s
  | _ => fun _ _ => 0

namespace Angles

variable (c : Angles g target) {x : Grid g target}

/-- All physical optional writes in cell coordinates. -/
def fire (x : Grid g target) := c.lay x.commands

theorem fire_eq (x : Grid g target) (s : Site g target) {i : ℤ} (hi : Narrow i) (t : ℤ) :
    c.fire x (c.socket s i t) = x s i t := c.read x.commands (.button s) hi t

theorem fired (safe : Switched x) {z : ℤ} (fire : c.fire x z ≠ 0) :
    ∃ (s : Site g target) (i t : ℤ), openAt s i ∧ c.socket s i t = z ∧ x s i t ≠ 0 := by
  obtain ⟨a,i,t,_,eq,hit⟩ := c.recover fire
  cases a with
  | button s => exact ⟨s,i,t,safe.openSite hit,eq,hit⟩
  | test | track => exact (hit rfl).elim

theorem delivered (safe : Switched x) (j : Jet g target) (a : Aisle g target)
    (s : Site g target) {i t : ℤ} (same : Jet.dest j s = a)
    (hit : x s (i-Jet.column j) (t-Jet.delay j) ≠ 0) :
    c.fire x (c.atCell a i t-c.tap j) = x s (i-Jet.column j) (t-Jet.delay j) := by
  have place := c.landing j s (i-Jet.column j) (t-Jet.delay j)
  rw [sub_add_cancel,sub_add_cancel,same] at place
  rw [atCell,← eq_sub_iff_add_eq.mpr place]
  exact c.fire_eq x s (safe.openSite hit).narrow _

theorem drop_dark (safe : Switched x) (j : Jet g target) {z : ℤ}
    (off : c.fire x (z-c.tap j) = 0) :
    c.lay (x.dropAt j) z = 0 := by
  by_contra nz
  obtain ⟨a,i,t,_,rfl,effect⟩ := c.recover nz
  refine effect (Finset.sum_eq_zero fun s _ => ?_)
  by_cases inPlace : Jet.dest j s = a
  · have empty : x s (i-Jet.column j) (t-Jet.delay j) = 0 := by
      by_contra hit
      exact hit ((c.delivered safe j a s inPlace hit).symm.trans off)
    simp [empty]
  · exact if_neg inPlace

theorem drop_lit (safe : Switched x) (j : Jet g target) (s : Site g target)
    {i t : ℤ} (here : openAt s i) :
    c.lay (x.dropAt j) (c.socket s i t + c.tap j) = Jet.sign j * x s i t := by
  rw [socket,atCell,c.landing]
  change c.lay (x.dropAt j) (c.atCell _ _ _) = _
  rw [c.read _ _ (here.reached j),Grid.dropAt,add_sub_cancel_right,add_sub_cancel_right,Fintype.sum_eq_single s]
  · exact if_pos rfl
  · intro w ne
    by_cases same : Jet.dest j w = Jet.dest j s
    · by_cases hit : x w i t = 0
      · simp [hit]
      · have eq : c.atCell (.button w) i t = c.atCell (.button s) i t :=
          add_right_cancel ((c.landing j w i t).trans (by rw [same]; exact (c.landing j s i t).symm))
        have id := (c.unique (safe.openSite hit).narrow here.narrow eq).1
        exact (ne (Aisle.button.inj id)).elim
    · exact if_neg same

theorem delivery (safe : Switched x) (j : Jet g target) (z : ℤ) :
    c.lay (x.dropAt j) z = Jet.sign j * c.fire x (z-c.tap j) := by
  by_cases off : c.fire x (z-c.tap j) = 0
  · rw [c.drop_dark safe j off,off,mul_zero]
  · obtain ⟨s,i,t,h,eq,_⟩ := c.fired safe off
    rw [← eq,c.fire_eq x s h.narrow,← eq_sub_iff_add_eq.mp eq,c.drop_lit safe j s h]

end Angles

end

end Planar.Relay
