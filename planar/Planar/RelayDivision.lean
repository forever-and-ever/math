import Planar.RelayBlast

/-!
# The division certificate at a cursor

No lower bound of four beats is assumed of a register gap. Instead,
the phase restriction on each observation in the certificate ensures
that every burst under consideration must leave by a different exit.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

variable {g : Scale} {target n k j f : Nat} {c : Clock} {r : Reading} {d : Int} {v b y : Rat}

/-- The certificate may rescale both coordinates, but it always
asks for a denominator with constant term one. -/
def active (c : Clock) (r : Reading) (n : Nat) : Live :=
  fun s a b => Minor c b 1 ∧ r (.band s) n (a/b)

theorem fee_far (long : Bool) : 180 * beat < fee long := by cases long <;> decide

theorem Burst.phase (h : Burst c target r n k v b d j f y) : k%41 = f%41 := by
  rw [h.distance, Nat.add_mod, Nat.mul_mod, show beat%41 = 0 by decide]
  simp

theorem Burst.far (h : Burst c target r n k v b d j f y) (other : k%41 ≠ 12) :
    180 * beat < f := by
  rcases h.exit with ⟨a, _⟩ | ⟨tag, _⟩ | ⟨clock, _⟩
  · exact a
  · exact (other (h.phase.trans tag)).elim
  · rcases clock with rfl | rfl
    · exact fee_far false
    · exact fee_far true

theorem Flash.far (flash : Flash g target c r) (h : Head c k d v b) (other : k%41 ≠ 12)
    (run : r (.band .reflection) n (c.Z^k*v/b)) : 180 * beat < k := by
  obtain ⟨_, _, _, out⟩ := flash.burst h run
  exact (out.far other).trans_le (by rw [out.distance]; exact Nat.le_add_right _ _)

private theorem Burst.arithmetic (h : Burst c target r n k v b d j f y)
    (no : ¬reserved ((k : Int)%41)) :
    (f : Int)%2 = 0 ∧ ∃ i, burstExit ((k : Int)%41) (flip j*d) = some i ∧
      r (.band i) n (((flip j : Rat)*v - ↑(flip j*d)*y)/y) := by
  have ph : (k : Int)%41 = (f : Int)%41 := by have := h.phase; omega
  rw [ph]
  rcases h.exit with ⟨_, e⟩ | ⟨tag, _⟩ | ⟨clock, _⟩
  · exact e
  · exact (no (by rw [ph, show (f : Int)%41 = 12 by omega]; rfl)).elim
  · rcases clock with rfl | rfl <;> exact (no (by rw [ph]; decide)).elim

theorem Burst.event (out : Burst c target r n k v b d j f y) (head : Head c k d v b)
    (other : k%41 ≠ 12) :
    Calendar.event c.z beat (active c r n) .reflection k d v b := by
  have far := out.far other
  have dist := out.distance
  refine ⟨by omega, .inr (.inr (.inl ⟨rfl, ?_⟩))⟩
  by_cases yes : reserved ((k : Int)%41)
  · exact .inl yes
  obtain ⟨even, i, rule, next⟩ := out.arithmetic yes
  have parity : k%2 = j%2 := by
    rw [dist, Nat.add_mod, Nat.mul_mod, show beat%2 = 1 by decide, show f%2 = 0 by omega]
    simp
  have sign : polarity k = flip j := by
    unfold polarity Scale.flip
    split_ifs <;> omega
  refine .inr ⟨i, by rw [sign]; exact rule, ?_⟩
  by_cases one : j = 0
  · subst j
    obtain ⟨eq, den, _⟩ := out.single
    have digit : -v + d*y = (flip 0 : Rat)*v - ↑(flip 0*d)*y := by
      rw [show flip 0 = -1 by rfl]
      push_cast
      ring
    refine .inl ⟨by omega, ?_⟩
    rw [zpow_natCast]
    exact ⟨low_less head.back (head.num.distant head.gap), by rw [← den, digit]; exact next⟩
  · refine .inr ⟨f, by omega, ?_, ?_, ?_⟩
    · unfold tint
      have := out.phase
      omega
    · split
      · have := Nat.mul_le_mul_right beat (show 2 ≤ j by omega)
        omega
      · have := Nat.mul_le_mul_right beat (show 1 ≤ j by omega)
        omega
    · rw [sign, ← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast]
      have eq : (1 + c.Z^beat)*b + ((flip j : Rat)*c.Z^f - c.Z^(k+beat))*v = c.echo beat*y :=
        out.sum.symm
      change active c r n i
        ((flip j : Rat)*(1+c.Z^beat)*v - ↑(flip j)*d*_)
        ((1+c.Z^beat)*b + ((flip j : Rat)*c.Z^f - c.Z^(k+beat))*v)
      rw [eq]
      refine ⟨out.low, ?_⟩
      have num : (flip j : Rat)*(1+c.Z^beat)*v - ↑(flip j)*d*(c.echo beat*y) =
          c.echo beat*((flip j : Rat)*v - ↑(flip j*d)*y) := by
        unfold Clock.echo
        push_cast
        ring
      rw [num, mul_div_mul_left _ _ (c.echo_ne _)]
      exact next

private theorem delayed {s : Band} {t : Nat} (off : offRegister s k)
    (ask : waitFor s = some ((t : Int)%82)) : (k-t)%41 ≠ 12 ∨ k < t := by
  have h := (Bool.and_eq_true _ _).mp off
  have ne : ((k : Int) - (t : Int)%82)%41 ≠ 12 := by
    simpa [ask] using h.2
  omega

private theorem Lens.test (lens : Lens g target c r) {s : Band}
    (off : offRegister s k) (h : Head c k d v b) (seen : r (.band s) n (c.Z^k*v/b)) :
    event c.z beat (active c r n) s k d v b := by
  by_cases dot : s = .reflection
  · subst s
    have ne : k%41 ≠ 12 := by
      have t : (k : Int)%41 ≠ 12 := by simpa [offRegister, waitFor] using off
      omega
    obtain ⟨_, _, _, out⟩ := Flash.burst lens.flash h seen
    exact out.event h ne
  rcases lens.menu dot h seen with ⟨room, i, rule, hit⟩ | ⟨t, room, short, ask, hit⟩ |
    ⟨pay, large, _⟩
  · exact ⟨by omega, .inl ⟨i, rule, h.back, hit⟩⟩
  · have ne := (delayed off ask).resolve_right (not_lt.mpr short.le)
    have left : Head c (k-t) d v b := { h with gap := by omega }
    have far := Flash.far lens.flash left ne hit
    refine ⟨by omega, .inr (.inl ⟨_, ask, ↑(k-t : Nat), by omega, by omega, ?_, h.back, ?_⟩)⟩
    · omega
    · rw [zpow_natCast]; exact hit
  · have := g.floor_high.2
    have small : 4*beat ≤ 10000*stepSize := by decide
    exact ⟨by omega, .inr (.inr (.inr pay))⟩

theorem Lens.law (lens : Lens g target c r) (n : Nat) :
    OffRegisterLaw c.z beat (active c r n) c.ring := by
  intro s t off d v b pos nz small num fv fb seen
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le pos.le
  obtain ⟨den, hit⟩ := seen
  rw [zpow_natCast] at hit
  exact lens.test off ⟨by omega, nz, small, num, den, .funded fv num, .funded fb den⟩ hit

/-- A live cursor at the first reflection of the division must reach
the payment lane at the exact unscaled echo. -/
theorem Lens.divide (lens : Lens g target c r) {a t : Nat}
    (room : 4*beat < a) (wait : 4*beat < t)
    (kind : (a%82 = 8 ∧ t%82 = 4 ∧ d = 1) ∨ (a%82 = 50 ∧ t%82 = 44 ∧ d = -1))
    (seen : r (.band .reflection) n (c.Z^a*d/c.echo (a+t))) :
    (a = 2*t ∨ a = 3*t) ∧ r (.band .pay) n (c.Z^a/c.echo a) := by
  have hit : active c r n .reflection (c.Z^(a : Int)*d) (1+c.Z^((a : Int)+t)) := by
    rw [← Int.natCast_add, zpow_natCast, zpow_natCast]
    exact ⟨c.echo_low (by omega : 0 < a+t), seen⟩
  have tags : ((a : Int)%82 = 8 ∧ (t : Int)%82 = 4 ∧ d = 1) ∨
      ((a : Int)%82 = 50 ∧ (t : Int)%82 = 44 ∧ d = -1) := by omega
  have high := beat_pos
  have tag := beat_phase
  obtain ⟨rates, _, pay⟩ := classify_over c.nz c.mem (lens.law n) (by omega)
    (by omega) (by omega) (by omega) tags hit
  rw [zpow_natCast] at pay
  exact ⟨by omega, pay⟩

end Planar.Relay
