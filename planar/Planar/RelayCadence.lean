import Planar.RelayLocal

/-!
# The clock margins

The first member of the progression has a fixed phase, independent
of the input and of the choice of bias. Every pulse is at least that
far from its predecessor. An independent potential counts how many
more beats a finite plan must spend.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

variable {g : Scale} {j k n target : ℕ} {d : ℤ} {s t : Cursor} {b : Bool}

/-- The progression starts strictly between 1.862 and 1.863 beats. -/
theorem seed_bounds (g : Scale) :
    1862*beat < 1000*seed g ∧ 1000*seed g < 1863*beat := by
  have wide := g.wide
  have room : stagger ≤ 10000*stepSize := by decide
  have phase : g.shift ≡ stepSize - stagger%stepSize [MOD stepSize] := by
    have eq := g.offset_high.modEq_zero_nat
    have rem : stagger%stepSize ≤ stepSize := (Nat.mod_lt _ stepSize_pos).le
    have pos : stepSize ≤ g.bias := by omega
    have same : g.bias ≡ stepSize [MOD stepSize] := eq.trans (dvd_refl _).modEq_zero_nat.symm
    exact same.sub (room.trans wide.le) rem (Nat.mod_modEq _ _).symm
  have block : 41*(stepSize+g.shift) ≡ 41*(stepSize-stagger%stepSize) [MOD beat] :=
    ((show stepSize + g.shift ≡ g.shift [MOD stepSize] from Nat.add_mod_left ..).trans
      phase).mul_left' 41
  have unit := block.add_right 504
  change (g.addr stepSize)%beat = _ at unit
  rw [seed,unit]
  decide

theorem far (g : Scale) (n : ℕ) : 180*beat < g.addr n := by
  have high := g.tall
  unfold addr beat
  omega

theorem Eligible.separated (h : Eligible g k) : seed g ≤ k := by
  rcases h with ⟨space,_⟩ | ⟨n,rfl,_⟩
  · exact space
  · have high := far g n
    have low := seed_small g
    omega

theorem Strike.separated (h : Strike g s k d t) : seed g ≤ k := by
  have small := seed_small g
  cases s with
  | negative i => exact Eligible.separated h.2.2.2.1
  | positive i => exact Eligible.separated h.2.2.2.1
  | home => exact h.2.2.1
  | confirm =>
    obtain ⟨⟨m,rfl,_⟩,_⟩ := h.2.2
    have high := far g m
    omega
  | refund =>
    have high : 180*beat < k := h.2.2.1
    omega
  | band lane =>
    by_cases turn : lane = .reflection
    · subst lane
      exact h.2.2.1
    · have high := g.floor_high.1
      have long := far g 0
      rcases h.first turn with ⟨extra,_⟩ | ⟨_,extra,_⟩ <;> omega
  | rise | arm | settle => exact h.2.2.elim

theorem Order.sign (o : Order g target s k d b) :
    (d = 0 ∨ d = 1 ∨ d = -1) ∧ (b = true → d = 0) := by
  cases o with
  | dot hit => exact ⟨.inr hit.1,by simp⟩
  | wait | rise | stop => simp

theorem Order.separated (o : Order g target s k d b) (high : 180*beat ≤ target)
    (pulse : d ≠ 0 ∨ b = true) :
    seed g ≤ k + (if b then beat else 0) := by
  cases o with
  | dot hit => exact hit.separated
  | wait => simp at pulse
  | rise h => exact h.separated
  | stop =>
    have small := seed_small g
    simp
    omega

/-- A lower bound in beats on the remaining inspection time. -/
def reserveTime : Cursor → ℕ
  | .negative i => 2*i
  | .positive i => 2*i+1
  | .home | .band .reflection => 180
  | _ => 0

theorem Strike.allowance (h : Strike g s k d t) :
    reserveTime s * beat ≤ k + reserveTime t * beat := by
  have gap := (seed_high g).trans_le h.separated
  cases s with
  | negative i =>
    obtain ⟨_,_,_,next⟩ := h.2.2
    split at next
    next z => simp [z,reserveTime]
    next nz =>
      rw [next,reserveTime,reserveTime,show 2*i = 2*(i-1)+1+1 by omega,Nat.add_mul,one_mul]
      omega
  | positive i =>
    obtain ⟨_,_,_,rfl⟩ := h.2.2
    rw [reserveTime,reserveTime,Nat.add_mul,one_mul]
    omega
  | home =>
    obtain ⟨_,_,rfl⟩ := h.2.2
    rw [reserveTime,entry,reserveTime]
    omega
  | band lane =>
    cases lane with
    | reflection =>
      obtain ⟨_,way⟩ : First g k d t := h.2.2
      rw [reserveTime]
      rcases way with ⟨high,_⟩ | ⟨_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨timer,rfl⟩
      · omega
      · rw [entry,reserveTime]
        omega
      · rw [reserveTime]
        omega
      · rw [reserveTime]
        omega
    | _ => simp [reserveTime]
  | _ => simp [reserveTime]

theorem Order.allowance (o : Order g target s k d b) :
    reserveTime s * beat ≤ k ∨
    (s = .band .reflection ∧ k = beat ∧ d = 0 ∧ b = false) := by
  cases o with
  | wait time =>
    cases s with
    | band lane =>
      cases lane with
      | reflection => exact .inr ⟨rfl,time.2,rfl,rfl⟩
      | _ => exact .inl (by simp [reserveTime])
    | negative | positive | home => exact time.2.elim
    | _ => exact .inl (by simp [reserveTime])
  | dot hit =>
    left
    cases s with
    | negative i =>
      obtain ⟨_,_,_,next⟩ := hit.2.2
      split at next
      next z => simp [z,reserveTime]
      next => contradiction
    | positive i => exact (Cursor.noConfusion hit.2.2.2.2.2)
    | home => exact Cursor.noConfusion hit.2.2.2.2
    | band lane =>
      cases lane with
      | reflection =>
        obtain ⟨_,way⟩ : First g k d (.band .reflection) := hit.2.2
        rw [reserveTime]
        rcases way with ⟨high,_⟩ | ⟨_,⟨_,bad⟩ | ⟨_,bad⟩⟩ | ⟨timer,_⟩
        · exact high.le
        · contradiction
        · contradiction
        · rcases timer with rfl | rfl
          · exact (fee_far false).le
          · exact (fee_far true).le
      | _ => simp [reserveTime]
    | _ => simp [reserveTime]
  | rise | stop => exact .inl (by simp [reserveTime])

end Planar.Relay
