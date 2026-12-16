import Planar.RelayRise

/-!
# Every successful reading gives a numerical walk

The initial progression stops at the first working address. Its
penultimate entry is address zero, not a legal positive length.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale Mortality OneCounter Compiler

variable {g : Scale} {target n k j m : Nat} {c : Clock} {r : Reading}

theorem addr_strict (g : Scale) : StrictMono g.addr := by
  intro i j lt
  unfold addr
  omega

theorem addr_add (g : Scale) (k : Nat) : g.addr (k+stepSize) = g.addr k + beat := by
  unfold addr beat
  omega

theorem first_address (g : Scale) : g.Accept (g.addr stepSize) :=
  ⟨stepSize, rfl, stepSize_pos, .inl (dvd_refl _)⟩

/-- Either still entering the register, or already at a positive
address. The walk is oriented from the target towards the current gap. -/
def Aim (g : Scale) (target k : Nat) :=
  (k ≤ g.addr 0 ∧ Reaches g.Jump target stepSize) ∨
    ∃ m, k = g.addr m ∧ 0 < m ∧ Reaches g.Jump target m

theorem Aim.working (h : Aim g target (g.addr m)) (pos : 0 < m) :
    Reaches g.Jump target m := by
  rcases h with ⟨bad, _⟩ | ⟨i, eq, _, trace⟩
  · exact (not_lt_of_ge bad (addr_strict g pos)).elim
  · exact (addr_strict g).injective eq ▸ trace

theorem Aim.before (h : Aim g target (k+beat)) (valid : Eligible g k) :
    Aim g target k := by
  have real (ok : g.Accept k) : Aim g target k := by
    obtain ⟨m, rfl, pos, legal⟩ := ok
    have head : Aim g target (g.addr (m+stepSize)) := by rw [addr_add]; exact h
    exact .inr ⟨m, rfl, pos, .tail (head.working (by omega)) ⟨legal, pos, .inl rfl⟩⟩
  rcases valid with ⟨_, i, eq⟩ | ok
  · cases i with
    | zero =>
      have atStart : k = g.addr stepSize := by simpa using eq
      exact real (by rw [atStart]; exact first_address g)
    | succ i =>
      have back : k + i*beat = g.addr 0 := by
        have line : g.addr stepSize = g.addr 0 + beat := by simpa using addr_add g 0
        rw [Nat.succ_mul, ← Nat.add_assoc, line] at eq
        exact Nat.add_right_cancel eq
      refine .inl ⟨by omega, ?_⟩
      rcases h with ⟨_, trace⟩ | ⟨m, e, pos, path⟩
      · exact trace
      · have large := addr_strict g pos
        have gone : i = 0 := by
          by_contra nz
          have := Nat.mul_le_mul_right beat (show 1 ≤ i by omega)
          omega
        have same : g.addr m = g.addr stepSize := by
          rw [gone, zero_mul, add_zero] at back
          rw [← e, back]
          simpa using (addr_add g 0).symm
        exact (addr_strict g).injective same ▸ path
  · exact real ok

theorem Aim.enter (h : Aim g target (seed g)) : Reaches g.Jump target stepSize := by
  rcases h with ⟨_, trace⟩ | ⟨m, eq, _, _⟩
  · exact trace
  · have small := Nat.mod_lt (g.addr stepSize) (show 0 < beat by decide)
    have := g.deep m
    unfold seed at eq
    omega

theorem Lens.walk (lens : Lens g (g.addr target) c r) (big : 0 < target) (pos : 0 < k)
    (le : j ≤ 100) (run : r (.negative j) n (-c.amount k)) : Aim g target k := by
  induction n using Nat.strong_induction_on generalizing j k with
  | h n ih =>
    have head := Head.stored c pos
    have input : r (.negative j) n (c.Z^k*(-1)/c.echo k) := by
      rw [c.negative]; exact run
    obtain ⟨valid, _, l, lt, next⟩ := lens.negative le head.neg input
    have forward {p : Nat} (small : p < 100) (step : r (.positive p) l (c.amount k)) :
        Aim g target k := by
      have check : r (.positive p) l (c.Z^k*1/c.echo k) := by rw [mul_one]; exact step
      have tail := (lens.positive small head check).2.2
      exact ih l lt pos small.le (by rw [← c.after_pos]; exact tail)
    have turn {long : Bool} (ok : g.Accept k) (phase : k%82 = 12)
        (step : r (.arm long) l (c.Z^k*sign long/c.echo k)) : Aim g target k := by
      obtain ⟨m, rfl, good, legal⟩ := ok
      obtain ⟨p, edge, size, out⟩ := lens.contract legal good phase step
      have live := ih l lt (by have := g.deep p; omega : 0 < g.addr p) (j := 100) le_rfl out
      exact .inr ⟨m, rfl, good, .tail (live.working (by omega)) edge⟩
    rw [c.after_neg] at next
    split at next
    · rcases next with more | done | rise | ⟨ok, tag, short⟩ | long
      · exact forward (by decide) more
      · exact .inr ⟨target, done, big, .refl _⟩
      · exact (ih l lt (by omega : 0 < k+beat) (j := 100) le_rfl
          (lens.rise_at valid rise)).before valid
      · exact turn (long := false) ok tag (by
          rw [show sign false = 1 by rfl, Int.cast_one, mul_one]
          exact short)
      · have check : r .confirm l (c.Z^k*1/c.echo k) := by rw [mul_one]; exact long
        obtain ⟨ok, tag, _, ready⟩ := lens.confirm head check
        exact turn (long := true) ok tag (by
          rw [show sign true = -1 by rfl, Int.cast_neg, Int.cast_one, c.negative, ← c.after_pos]
          exact ready)
    · exact forward (by omega) next

/-- A successful launch in any implementation of the observation
interface implies halting, including all possible early reflections. -/
theorem Lens.halts {i : Nat} (lens : Lens g (g.addr (g.input i)) c r)
    (start : r (.band .reflection) n (-c.Z^(seed g))) : SourceMachine.U2Halts i := by
  have pos : 0 < seed g := (Nat.zero_le _).trans_lt (seed_high g)
  have load := lens.load pos (seed_tag g) start
  have big := stepSize_pos.trans (g.opened i).1
  exact (g.exact_input i).mp (lens.walk big pos le_rfl load).enter

end Planar.Relay
