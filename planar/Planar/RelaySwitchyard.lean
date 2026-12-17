import Planar.RelayBank

/-!
# From a set of physical switch positions to arbitrary rows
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

variable (c : Angles g target) {p q : Plan g target} {x : Grid g target}
  {n : ℕ} {z : ℤ}

theorem to_port (safe : Switched x) (past : x.Follows p n)
    (left : z ≤ c.port n) : c.fire x z = c.fire p.grid z := by
  rcases le_or_gt z (c.baseAt n:ℤ) with prior|current
  · exact c.fixed_before safe past prior
  · have not := c.port_clear current.le left
    have off (y : Grid g target) (h : Switched y) : c.fire y z = 0 := by
      by_contra lit
      obtain ⟨s,i,t,ok,rfl,_⟩ := c.fired h lit
      exact not (c.label ok)
    rw [off x safe,off _ p.switched]

theorem front (safe : Switched x) (past : x.Follows p n) (left : z ≤ c.port n) :
    c.exposed p x z = c.lay p.field z := by
  have eq : c.fast x z = c.fast p.grid z := by
    rw [fast,fast]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [c.to_port safe past (by have := c.bounds j; omega)]
  rw [exposed,eq,sub_self,add_zero]

theorem previous_design (kept : Grid.Retains p q n) (high : 180*beat ≤ target)
    (left : z ≤ c.port n) : c.design p z = c.design q z := by
  have before : z < c.baseAt (n+1) := by have := c.ordered n; omega
  have past := kept.previous high
  have no : q.grid.Follows q ((n:ℤ)+1) := fun _ _ _ _ => rfl
  have same := c.amendment kept high q.switched no before
  have rev : q.grid.Follows p n := fun _ _ _ lt => (past _ _ _ lt).symm
  rw [c.front q.switched rev left] at same
  rw [design,design,c.to_port p.switched past left,same,c.marker_frozen kept high before.le]

theorem pair_known (safe : Switched x) (past : x.Follows p n)
    (before : z < c.baseAt (n+1)) (paired : c.layout z = .pair) :
    c.exposed p x z = c.lay p.field z := by
  rw [layout] at paired
  split at paired
  · contradiction
  · rw [recur] at paired
    cases found : c.locate z with
    | none => simp [found] at paired
    | some v =>
      obtain ⟨a,i,t,h⟩ := v
      have eq : c.atCell a i t = z := c.locate_eq.mp found
      subst z
      rw [found] at paired
      change a.tile i = .pair at paired
      rw [c.exposed_eq safe _ _ h,c.read _ _ h]
      have keep : x.spray a i t = p.grid.spray a i t := by
        cases a with
        | button => rw [Grid.spray_button,Grid.spray_button]
        | test => contradiction
        | track u d =>
          cases u with
          | challenge => contradiction
          | signal b =>
            cases d with
            | main =>
              have early := c.frameBound (c.tracks (.signal b) h).1 before
              rw [Grid.spray_signal,Grid.spray_signal,Grid.main_signal,Grid.main_signal,
                Grid.tax_known past early]
            | high s => rw [Grid.high_signal,Grid.high_signal]
            | _ => cases b <;> contradiction
      rw [keep,sub_self,add_zero]

theorem unlit (p : Plan g target) (x : Grid g target) (safe : Switched x)
    (slot : c.layout z = .button) : c.exposed p x z = 0 := by
  obtain ⟨s,i,t,h,rfl⟩ := c.switch_at slot
  have black := (c.button_blank p slot).2
  rw [socket,c.read _ _ h.narrow] at black
  rw [socket,c.exposed_eq safe _ _ h.narrow,Grid.spray_button,Grid.spray_button,black]
  rfl

end Angles

end

end Planar.Relay
