import Planar.RelaySpill

/-! # Measuring a division and paying the exact fee -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

/-- Positive value just after a negative register pulse. -/
def Clock.amount (c : Clock) (k : Nat) := c.Z^k/c.echo k

variable {g : Scale} {target n k t a m : Nat} {c : Clock} {r : Reading} {long : Bool}
  {d : Int} {v b : Rat}

theorem Head.literal (pos : 0 < k) (unit : d = 1 ∨ d = -1)
    (den : Low c.z b 1) (price : Price c b 800) : Head c k d d b := by
  have mag : |d| = 1 := by rcases unit with rfl | rfl <;> decide
  exact ⟨pos, by omega, by omega, low_literal c d, den,
    (Price.literal d).weaken (by omega), price⟩

theorem Head.echo (pos : 0 < k) (big : 0 < t) (unit : d = 1 ∨ d = -1) :
    Head c k d d (c.echo t) :=
  .literal pos unit (c.echo_low big) ((c.echo_price t).weaken (by decide))

theorem Head.stored (c : Clock) (pos : 0 < k) : Head c k 1 1 (c.echo k) :=
  .unit pos (low_one c) Price.one (by decide)
    (c.echo_low pos) ((c.echo_price k).weaken (by decide))

theorem Clock.after_pos (c : Clock) (k : Nat) :
    (1 - c.echo k)/c.echo k = -c.amount k := by
  rw [Clock.amount, ← neg_div, Clock.echo, show 1 - (1 + c.Z^k) = -c.Z^k by ring]

theorem Clock.after_neg (c : Clock) (k : Nat) :
    (-1 + c.echo k)/c.echo k = c.amount k := by
  rw [Clock.amount, Clock.echo, neg_add_cancel_left]

theorem Clock.negative (c : Clock) (k : Nat) :
    c.Z^k*(-1)/c.echo k = -c.amount k := by rw [Clock.amount, mul_neg_one, neg_div]

theorem Lens.load (lens : Lens g target c r) (pos : 0 < k) (tag : k%41 = 12)
    (seen : r (.band .reflection) n (-c.Z^k)) : r entry n (-c.amount k) := by
  have head := Head.literal pos (d := -1) (.inr rfl) (low_one c)
    (Price.one.weaken (by decide))
  have live : r (.band .reflection) n (c.Z^k*↑(-1 : Int)/1) := by
    rw [Int.cast_neg, Int.cast_one, mul_neg_one, div_one]
    exact seen
  obtain ⟨j, f, y, out⟩ := Flash.burst lens.flash head live
  have blank : Late c (f+beat+1) (1-1) 1 := ⟨0, by ring, Price.zero.weaken (by decide)⟩
  obtain rfl := out.lone lens (.inr rfl) (.inl tag) blank
  obtain ⟨rfl, rfl, hit⟩ := out.single
  rcases hit.home tag with ⟨_, tail⟩ | ⟨bad, _⟩
  · have line : 1-c.Z^k*↑(-1 : Int) = c.echo k := by
      unfold Clock.echo; push_cast; ring
    rw [line, Int.cast_neg, Int.cast_one, neg_neg, neg_one_mul, ← sub_eq_add_neg,
      c.after_pos] at tail
    exact tail
  · contradiction

private theorem Lens.strip (lens : Lens g target c r) (far : 0 < t) (tag : t%41 = 12)
    (seen : r (.band .reflection) n (c.Z^(fee long)/c.echo (t+fee long))) :
    r entry n (-c.amount t) := by
  let f := fee long
  have pos : 0 < f := by have := fee_far long; unfold f; omega
  have start : Head c f 1 1 (c.echo (t+f)) :=
    .unit pos (low_one c) Price.one (by decide)
      (c.echo_low (by omega)) ((c.echo_price _).weaken (by decide))
  have hit := lens.tick (long := long) start (by rw [mul_one]; exact seen)
  let y := c.echo (t+f) - c.Z^f
  have high : Head c f (-1) (-1+c.Z^t) y := by
    have small : Low c.z (c.Z^t) 0 := by
      simpa only [mul_one] using Price.one.distant (c := c) far
    have low : Low c.z (c.Z^f) 0 := by
      simpa only [mul_one] using Price.one.distant (c := c) pos
    refine ⟨pos, by decide, by decide, low_more ?_ small,
      low_less start.back low, ?_, ((c.echo_price _).sub (Price.power c f)).weaken (by decide)⟩
    · simpa only [Int.cast_neg, Int.cast_one] using low_literal c (-1)
    · exact (Price.one.neg.add (Price.power c t)).weaken (by decide)
  have old : -1+y = c.Z^f*(-1+c.Z^t) := by
    unfold y Clock.echo
    rw [pow_add]; ring
  have next : r (.band .reflection) n (c.Z^f*(-1+c.Z^t)/y) := by
    rw [← old]
    simpa only [Int.cast_one, mul_one, one_mul] using hit
  have pay := lens.tick (long := long) high next
  have clear : y-c.Z^f*(-1+c.Z^t) = 1 := by linear_combination old
  have pure : r (.band .reflection) n (-c.Z^t) := by
    rw [clear, div_one, Int.cast_neg, Int.cast_one, mul_one,
      show -(-1+c.Z^t)+ -1 = -c.Z^t by ring] at pay
    exact pay
  exact lens.load far tag pure

theorem Lens.bill (lens : Lens g target c r) (room : 180*beat < t)
    (tag : t%41 = 12) (pos : 0 < k) (tone : k%41 = fee long%41)
    (run : r (.band .reflection) n (c.Z^k/c.echo (t+k))) :
    k = fee long ∧ r entry n (-c.amount t) := by
  have head := Head.echo (c := c) pos (show 0 < t+k by omega) (d := 1) (.inl rfl)
  have endAt : r (.band .reflection) n (c.Z^k*↑(1 : Int)/c.echo (t+k)) := by
    rw [Int.cast_one, mul_one]; exact run
  obtain ⟨j, f, y, out⟩ := Flash.burst lens.flash head endAt
  have eq := (out.exit.timer (out.phase.symm.trans tone)).1
  have quiet : Late c (f+beat+1) (c.echo (t+k)-1) 1 := by
    have := out.distance
    rw [Clock.echo, add_sub_cancel_left]
    exact Late.power (by omega)
  obtain rfl := out.lone lens (.inl rfl) (.inr ⟨long, tone⟩) quiet
  have done := out.single.1.trans eq
  exact ⟨done, lens.strip (long := long) (by omega) tag (by rw [← done]; exact run)⟩

theorem Lens.pay (lens : Lens g target c r) (pos : 0 < a) (tone : a%41 = (12+fee long)%41)
    (seen : r (.band .pay) n (c.amount a)) :
    g.floor < a ∧ ∃ t, a = t + fee long ∧ t%41 = 12 ∧ r entry n (-c.amount t) := by
  have stored := Head.stored c pos
  have pay : r (.band .pay) n (c.Z^a*1/c.echo a) := by rw [mul_one]; exact seen
  obtain ⟨high, refund⟩ : g.floor < a ∧ r .refund n (-c.amount a) := by
    rcases lens.menu (by decide) stored pay with ⟨_, _, bad, _⟩ | ⟨_, _, _, bad, _⟩ |
        ⟨_, high, _, hit⟩
    · simp [plain] at bad
    · simp [waitFor] at bad
    · exact ⟨high, by rw [← c.after_pos]; exact hit⟩
  have again : r .refund n (c.Z^a*(-1)/c.echo a) := by rw [c.negative]; exact refund
  have tail := (lens.refund stored.neg again).2.2
  have rest : r .settle n (c.Z^a*1/c.echo a) := by
    rw [mul_one]
    change r .settle n (c.amount a)
    rw [← c.after_neg]
    exact tail
  obtain ⟨t, room, short, tag, hit⟩ := lens.settle stored rest
  have sum : a = t+(a-t) := (Nat.add_sub_of_le short.le).symm
  have note : (a-t)%41 = fee long%41 := by omega
  have live : r (.band .reflection) n (c.Z^(a-t)/c.echo (t+(a-t))) := by
    rw [← sum]
    simpa only [mul_one] using hit
  obtain ⟨paid, finish⟩ := lens.bill room tag (by omega : 0 < a-t) note live
  exact ⟨high, t, by omega, tag, finish⟩

/-- The arm selected by the register fixes the ratio of the division. -/
theorem Lens.contract (lens : Lens g target c r) (legal : Legal m) (pos : 0 < m)
    (tag : g.addr m%82 = 12)
    (seen : r (.arm long) n (c.Z^(g.addr m)*sign long/c.echo (g.addr m))) :
    ∃ p, g.Jump p m ∧ 2*g.charge < p ∧ r entry n (-c.amount (g.addr p)) := by
  have size : 0 < g.addr m := Nat.zero_le _ |>.trans_lt (g.deep m)
  have unit : sign long = 1 ∨ sign long = -1 := by cases long <;> decide
  obtain ⟨b, room, small, color, run⟩ := lens.arm (Head.echo size size unit) seen
  let a := g.addr m - b
  have gap : 0 < a := Nat.sub_pos_of_lt small
  have total : g.addr m = a+b := (Nat.sub_add_cancel small.le).symm
  have kind : (a%82 = 8 ∧ b%82 = 4 ∧ sign long = 1) ∨
      (a%82 = 50 ∧ b%82 = 44 ∧ sign long = -1) := by
    cases long with
    | false =>
      change (b : Int)%82 = 4 at color
      exact .inl ⟨by omega, by omega, rfl⟩
    | true =>
      change (b : Int)%82 = 44 at color
      exact .inr ⟨by omega, by omega, rfl⟩
  have high := Flash.far lens.flash (Head.echo gap size unit) (by omega) run
  have ready : r (.band .reflection) n (c.Z^a*sign long/c.echo (a+b)) := by
    rw [← total]; exact run
  obtain ⟨rateCase, pay⟩ := lens.divide (by omega) (by omega) kind ready
  have measured : a = b*rate long ∧ a%41 = (12+fee long)%41 := by
    rw [Nat.add_mod, timer_phase]
    cases long with
    | false =>
      have := kind.resolve_right (fun h => (by decide : sign false ≠ -1) h.2.2)
      change a = b*2 ∧ a%41 = (12%41 + 37)%41
      omega
    | true =>
      have := kind.resolve_left (fun h => (by decide : sign true ≠ 1) h.2.2)
      change a = b*3 ∧ a%41 = (12%41 + 38)%41
      omega
  obtain ⟨large, t, paid, clock, next⟩ := lens.pay gap measured.2 pay
  obtain ⟨p, rfl⟩ := Scale.settle large paid clock
  have trade : g.Trade m p long a b := ⟨total, measured.1, color, paid, large⟩
  exact ⟨p, ⟨legal, pos, .inr trade.action⟩, trade.action.1, next⟩

end Planar.Relay
