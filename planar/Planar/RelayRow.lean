import Planar.RelayIsolate

/-!
# The local certification tests

The signed equality for the end pin omits the negative high response
of an earlier end pin: that response occurs at the gate itself, not
in a frame before the gate. Tests for earlier frames determine the
entire past, including the pin at a short end.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target n : ℕ} {p q : Plan g target} {t : ℤ}
  {x : Grid g target}

namespace Grid

/-- Zero iff the two challenge fields are both bits. -/
def check (x : Grid g target) (t : ℤ) :=
  x none 0 t + x.impulse .wake 0 t - x.impulse .close 0 t - lamp (t = 0)

/-- The sum at the field checking the nonzero pin v. -/
def verify (x : Grid g target) (v : Post) (i t : ℤ) :=
  x none (i+v) t - x.impulse (.report v) i t

/-- Exclude a simultaneous end forecast and start. -/
def clash (x : Grid g target) (i t : ℤ) := x.impulse .wake i t + x.impulse .close i t

/-- All the tests used for extending a prefix. -/
structure Checked (x : Grid g target) (t : ℤ) : Prop where
  tied : x.Tied t
  balance : ∀ v, x.net v 0 t = 0
  next : ∀ w i, 0 ≤ i → i < 6 → x.chain w i t = 0
  posts : ∀ v, x.verify v 0 t = 0
  challenge : x.check t = 0
  space : Bit (x.clash 0 t)

end Grid

namespace Plan

theorem verify (p : Plan g target) (high : 180*beat ≤ target) (v : Post) (t : ℤ) :
    p.grid.verify v 0 t = 0 := by
  rw [Grid.verify,zero_add,grid,pin_at,impulse_zero p high,sub_self]

theorem challenge (p : Plan g target) (high : 180*beat ≤ target) (t : ℤ) :
    p.grid.check t = 0 := by
  rw [Grid.check,grid,pin_zero,impulse_zero p high,impulse_zero p high]
  by_cases z : t = 0 <;> simpa [Trigger.test,lamp,z] using Trigger.settle p t high

theorem unclashed (p : Plan g target) (high : 180*beat ≤ target) (t : ℤ) :
    Bit (p.grid.clash 0 t) := by
  rw [Grid.clash,impulse_zero p high,impulse_zero p high,lamp.exclusive]
  exact Trigger.exclusive

theorem checked (p : Plan g target) (high : 180*beat ≤ target) (t : ℤ) :
    p.grid.Checked t :=
  ⟨⟨p.switched,p.total 0 t,fun s i _ _ => p.link s.val i t⟩,
    fun v => p.net v 0 t,fun w _ => p.chain w t,fun v => p.verify high v t,
    p.challenge high t,p.unclashed high t⟩

end Plan

namespace Grid

/-- Agreement of the ordinary slots suffices for all impulses. -/
theorem impulse_eq (prior : x.Follows p t)
    (current : ∀ s i, x (some s) i t = p.grid (some s) i t)
    (r : Trigger) (i : ℤ) :
    x.impulse r i t = p.grid.impulse r i t := by
  have paid (b : Bool) : x.half r b i t = p.grid.half r b i t := by
    have safe : 0 ≤ r.delay := by
      have size := Pace.order
      unfold Trigger.delay
      split <;> omega
    rw [half,half]
    rcases safe.eq_or_lt with now|past
    · rw [← now,sub_zero,current]
    · exact prior _ _ _ (by omega)
  rw [impulse,paid,paid,impulse]

/-- A matching edge prefix determines this entire frame. -/
theorem Checked.force (h : x.Checked n) (high : 180*beat ≤ target) (prior : x.Follows p n)
    (live : x.ballot n = p.fires n) :
    ∀ s i, x s i n = p.grid s i n := by
  have current := forced h.tied prior live h.next
  have pulses := impulse_eq prior current
  intro s i
  cases s with
  | some slot => exact current slot i
  | none =>
    by_cases pin : i ∈ pinset
    · by_cases zero : i = 0
      · subst i
        have test := h.challenge
        have right := p.challenge high n
        rw [check,pulses,pulses] at test
        rw [check] at right
        omega
      · let v : Post := ⟨i,Finset.mem_erase.mpr ⟨zero,pin⟩⟩
        have test := h.posts v
        have right := p.verify high v n
        rw [verify,zero_add,pulses] at test
        rw [verify,zero_add] at right
        exact (sub_eq_zero.mp test).trans (sub_eq_zero.mp right).symm
    · rw [h.tied.safe.off none i n pin,p.switched.off none i n pin]

/-- The start sum must vanish in every positive frame. -/
theorem Checked.cold (h : x.Checked n) (high : 180*beat ≤ target) (prior : x.Follows p n)
    (pos : n ≠ 0) : ¬Plan.Ignites (x.ballot n) := by
  have line := h.challenge
  have exclusive := h.space
  rw [check,wake high h.tied,close high prior,lamp.dark (show (n:ℤ) ≠ 0 by omega)] at line
  rw [clash,wake high h.tied,close high prior,lamp.exclusive] at exclusive
  intro start
  rw [lamp.lit start,lamp.dark (exclusive start)] at line
  have ok := h.tied.safe.bit none 0 n
  unfold Bit at ok
  omega

end Grid
end

end Planar.Relay
