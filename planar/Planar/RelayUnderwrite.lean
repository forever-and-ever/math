import Planar.RelayBackwash

/-!
# Causality of the provisional physical frame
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

variable (c : Angles g target) {p q : Plan g target} {x y : Grid g target}
  {n : ℕ} {z : ℤ}

theorem known (safe : Switched x) (safe' : Switched y)
    (past : ∀ s i (t : ℤ), t < n → x s i t = y s i t) (before : z ≤ c.baseAt n) :
    c.fire x z = c.fire y z := by
  by_cases hot : c.layout z = .button
  · obtain ⟨s,i,t,h,rfl⟩ := c.switch_at hot
    have time : t < n := by
      have first := (c.in_frame h t).1
      rw [base_cast] at before
      exact lt_of_not_ge (fun later =>
        first.not_ge (before.trans (mul_le_mul_of_nonneg_right later c.width_pos.le)))
    rw [c.fire_eq _ _ h.narrow,c.fire_eq _ _ h.narrow,past _ _ _ time]
  · have quiet (g' : Grid g target) (on : Switched g') : c.fire g' z = 0 := by
      by_contra lit
      obtain ⟨_,_,_,h,rfl,_⟩ := c.fired on lit
      exact hot (c.label h)
    rw [quiet x safe,quiet y safe']

theorem fixed_before (safe : Switched x) (past : x.Follows p n)
    (early : z ≤ c.baseAt n) : c.fire x z = c.fire p.grid z :=
  c.known safe p.switched past early

theorem fast_before (safe : Switched x) (past : x.Follows p n)
    (early : z ≤ c.baseAt n) : c.fast x z = c.fast p.grid z := by
  rw [fast,fast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [c.fixed_before safe past (by have := c.bounds j; omega)]

theorem exposed_before (safe : Switched x) (past : x.Follows p n)
    (early : z ≤ c.baseAt n) : c.exposed p x z = c.lay p.field z := by
  rw [exposed,c.fast_before safe past early,sub_self,add_zero]

theorem fixed_price (p : Plan g target) (z : ℤ) :
    c.lay p.field z - c.fast p.grid z = c.background z + c.lay (Grid.fixed p) z := by
  have diff : Grid.fixed p = p.ink - p.grid.spray := rfl
  rw [c.field_value,diff,c.lay_sub,c.fast_eq p.switched,add_sub_assoc]

theorem retain (kept : Grid.Retains p q n) (high : 180*beat ≤ target)
    (early : z < c.baseAt (n+1)) :
    c.lay p.field z - c.fast p.grid z = c.lay q.field z - c.fast q.grid z := by
  rw [c.fixed_price,c.fixed_price,lay,lay]
  cases found : c.locate z with
  | none => rfl
  | some v =>
    have before : c.atCell v.family v.col v.row < c.baseAt (n+1) :=
      lt_of_eq_of_lt (c.locate_eq.mp found) early
    rw [Option.elim_some,Option.elim_some,c.frozen kept high v.family v.inside before]

theorem amendment (kept : Grid.Retains p q n) (high : 180*beat ≤ target)
    (safe : Switched x) (next : x.Follows q ((n:ℤ)+1))
    (early : z < c.baseAt (n+1)) : c.exposed p x z = c.lay q.field z := by
  have paid := c.retain kept high early
  have continuation : x.Follows q ↑(n+1) := by simpa using next
  rw [exposed,c.fast_before safe continuation early.le]
  omega

theorem marker_frozen (kept : Grid.Retains p q n) (high : 180*beat ≤ target)
    (early : z ≤ c.baseAt (n+1)) : c.lay p.flag z = c.lay q.flag z := by
  have lag := c.enough
  have later := c.pitch_nontrivial
  have clear : z-c.lag ≤ c.baseAt n := by
    rw [base_cast,Nat.cast_succ,add_mul,one_mul] at early
    rw [base_cast]
    omega
  rw [c.markers,c.markers,c.fixed_before p.switched (kept.previous high) clear]

end Angles

end

end Planar.Relay
