import Planar.RelaySwitchyard

/-!
# Changing one socket without touching its past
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

/-- A single altered switch. -/
def Grid.toggle (x : Grid g target) (s : Site g target) (i t : ℤ) (b : Bool) : Grid g target :=
  fun r j u => if r = s ∧ j = i ∧ u = t then lamp (b = true) else x r j u

namespace Grid

variable {p : Plan g target} {x : Grid g target} {s : Site g target} {i t : ℤ}

theorem safe_toggle (safe : Switched x) (on : openAt s i) (t : ℤ) (b : Bool) :
    Switched (x.toggle s i t b) := by
  constructor
  · intro r j u
    rw [toggle]
    split
    · exact lamp.bit _
    · exact safe.bit ..
  · intro r j u off
    have ne : ¬(r = s ∧ j = i ∧ u = t) := by
      rintro ⟨rfl,rfl,_⟩
      exact off on
    rw [toggle,if_neg ne,safe.off _ _ _ off]

theorem Follows.toggle (past : x.Follows p t) (s : Site g target) (i : ℤ) (b : Bool) :
    (x.toggle s i t b).Follows p t := by
  intro r j u lt
  rw [Grid.toggle,if_neg (fun h => lt.ne h.2.2)]
  exact past _ _ _ lt

end Grid

namespace Angles

variable (c : Angles g target) {p : Plan g target} {x y : Grid g target}
  {s : Site g target} {i t z : ℤ}

theorem toggle_here (x : Grid g target) (on : openAt s i) (t : ℤ) (b : Bool) :
    c.fire (x.toggle s i t b) (c.socket s i t) = lamp (b = true) := by
  rw [c.fire_eq _ _ on.narrow,Grid.toggle,if_pos ⟨rfl,rfl,rfl⟩]

theorem toggle_away (x : Grid g target) (s : Site g target) (i t : ℤ) (b : Bool)
    (ne : z ≠ c.socket s i t) : c.fire (x.toggle s i t b) z = c.fire x z := by
  unfold fire lay
  cases eq : c.locate z with
  | none => rfl
  | some v =>
    obtain ⟨a,j,u,h⟩ := v
    cases a with
    | test | track => rfl
    | button r =>
      have diff : ¬(r = s ∧ j = i ∧ u = t) := by
        rintro ⟨rfl,rfl,rfl⟩
        exact ne (c.locate_eq.mp eq).symm
      exact if_neg diff

theorem fast_congr {v : ℤ} (prior : ∀ j, j < v → c.fire x j = c.fire y j) (le : z ≤ v) :
    c.fast x z = c.fast y z := by
  rw [fast,fast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prior _ (by have := c.bounds j; omega)]

/-- A setting of all sockets in a subinterval of one frame.
Outside the interval only the reference plan is used. -/
structure Propose (p : Plan g target) (n : ℕ) (l r : ℕ) (x : Grid g target) : Prop where
  safe : Switched x
  past : x.Follows p n
  away : ∀ z : ℤ, z < l ∨ r ≤ z → c.fire x z = c.fire p.grid z

theorem propose (p : Plan g target) (n l r : ℕ) : c.Propose p n l r p.grid :=
  ⟨p.switched,fun _ _ _ _ => rfl,fun _ _ => rfl⟩

end Angles

end

end Planar.Relay
