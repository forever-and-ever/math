import Planar.RelayJolt

/-!
# Signed fields of a provisional row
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

namespace Angles

variable (c : Angles g target) {p : Plan g target} {x y : Grid g target}
  {z : ℤ} {n l r : ℕ}

/-- The permitted adjustment of the two isolated comparisons. -/
structure ErrorAt (e : ℤ → ℤ) : Prop where
  bound : ∀ z, |e z| ≤ 200
  simple : ∀ z, e z ≠ 0 → c.layout z ≠ .button ∧ c.layout z ≠ .pair

theorem quiet : c.ErrorAt (fun _ => 0) :=
  ⟨fun _ => by decide,fun _ h => (h rfl).elim⟩

/-- Provisional writes and fields, correcting only their fast effects
and any discrepancy in the two comparison positions. -/
def draft (p : Plan g target) (x : Grid g target) (e : ℤ → ℤ) : Canvas :=
  fun z => ⟨decide (c.fire x z = 1),c.lay p.flag z,c.exposed p x z + e z⟩

theorem draft_eq (p : Plan g target) :
    c.draft p p.grid (fun _ => 0) = c.design p := by
  funext z
  simp [draft,exposed,design]

theorem draft_press (p : Plan g target) (safe : Switched x) (e : ℤ → ℤ) (z : ℤ) :
    lamp ((c.draft p x e z).press = true) = c.fire x z := by
  simp only [draft,decide_eq_true_eq]
  exact lamp.recover (c.fire_bit safe z)

theorem draft_past (p : Plan g target) (e : ℤ → ℤ) {v : ℤ}
    (prior : ∀ j, j < v → c.fire x j = c.fire y j) (lt : z < v) :
    c.draft p x e z = c.draft p y e z := by
  rw [draft,draft,exposed,exposed,c.fast_congr prior lt.le,prior z lt]

theorem draft_allowed (high : 180*beat ≤ target) (safe : Switched x)
    {e : ℤ → ℤ} (err : c.ErrorAt e) (before : z < c.baseAt p.extent) :
    (c.layout z).Allowed (c.draft p x e z) := by
  by_cases socket : c.layout z = .button
  · have no : e z = 0 := of_not_not fun nz => (err.simple z nz).1 socket
    rw [socket]
    exact ⟨(c.button_blank p socket).1,by simp [draft,c.unlit p x safe socket,no]⟩
  have off : (c.draft p x e z).press = false := by
    by_contra ne
    have hit : c.fire x z ≠ 0 := by
      rw [← c.draft_press p safe e,lamp.lit (Bool.eq_true_of_not_eq_false ne)]
      decide
    obtain ⟨s,i,t,h,rfl,_⟩ := c.fired safe hit
    exact socket (c.label h)
  by_cases pair : c.layout z = .pair
  · rw [pair]; exact off
  have dark : (c.draft p x e z).marker = 0 :=
    of_not_not fun hit => pair (c.mark_site p high hit before)
  cases h : c.layout z with
  | button => exact (socket h).elim
  | pair => exact (pair h).elim
  | _ => exact ⟨off,dark⟩

theorem draft_final (high : 180*beat ≤ target) {q : Plan g target}
    (keep : Grid.Retains p q n) (safe : Switched x) (next : x.Follows q ((n:ℤ)+1))
    {e : ℤ → ℤ} (matchAt : e z = 0) (before : z < c.baseAt (n+1)) :
    c.draft p x e z = c.design q z := by
  have prior : x.Follows q ↑(n+1) := by simpa using next
  rw [draft,design,c.fixed_before safe prior before.le,c.amendment keep high safe next before,
    c.marker_frozen keep high before.le,matchAt,add_zero]

theorem choose (present : c.Propose p n l r x)
    (start : c.baseAt n ≤ l) (stop : r ≤ c.baseAt (n+1)) (b : Bool)
    (lo : l ≤ z) (hi : z < r) (button : c.layout z = .button) :
    ∃ y, c.Propose p n l r y ∧ c.fire y z = lamp (b = true) ∧
      ∀ j, j < z → c.fire y j = c.fire x j := by
  obtain ⟨s,i,h,rfl⟩ := c.switch_in (n := n) button (by omega) (by omega)
  refine ⟨x.toggle s i n b,⟨Grid.safe_toggle present.safe h _ _,present.past.toggle _ _ _,?_⟩,
    c.toggle_here x h _ _,fun j le => c.toggle_away x s i _ b le.ne⟩
  intro j out
  rw [c.toggle_away _ _ _ _ _ (by omega),present.away _ out]

end Angles

end

end Planar.Relay
