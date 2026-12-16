import Planar.RelayLook

/-!
# One denominator for a burst of arbitrary length

Clear the common factor once, before the first reflection. At the j-th
observation the moving endpoint has coefficient ±1 and the initial
endpoint still has coefficient −1. Neither price grows with j.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

/-- The clearing factor at distance i. -/
def Clock.echo (c : Clock) (i : Nat) : Rat := 1 + c.Z^i

variable {g : Scale} {c : Clock} {r : Reading} {target n k f j : Nat} {v b y : Rat} {d : Int}

theorem Clock.echo_ne (c : Clock) (i : Nat) : c.echo i ≠ 0 :=
  (add_pos (by decide : (0 : Rat) < 1) (pow_pos c.pos i)).ne'

theorem Clock.echo_low (c : Clock) (pos : 0 < k) : Low c.z (c.echo k) 1 :=
  low_more (low_one c) (by simpa only [mul_one] using Price.one.distant (c := c) pos)

theorem Clock.echo_price (c : Clock) (k : Nat) : Price c (c.echo k) 2 :=
  Price.one.add (Price.power c k)

theorem Price.echo {m : Int} (h : Price c v m) (k : Nat) :
    Price c (c.echo k*v) (m+m) := by
  rw [Clock.echo, add_mul, one_mul]
  exact h.add (h.shift k)

theorem flip_sign (j : Nat) : flip j = -1 ∨ flip j = 1 := by
  unfold Scale.flip
  split
  · exact .inl rfl
  · exact .inr rfl

theorem flip_more (j : Nat) : flip (j+1) = -flip j := by
  unfold Scale.flip
  split_ifs <;> omega

theorem flip_abs (j : Nat) : |flip j| = 1 := by
  rcases flip_sign j with e | e <;> rw [e] <;> decide

theorem Price.flip {m : Int} (h : Price c v m) (j : Nat) :
    Price c ((Scale.flip j : Rat)*v) m := by
  rcases flip_sign j with e | e
  · rw [e, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact h.neg
  · rw [e, Int.cast_one, one_mul]
    exact h

theorem low_flip (h : Low c.z v d) (j : Nat) :
    Low c.z ((flip j : Rat)*v) (flip j*d) := by
  rcases flip_sign j with e | e
  · rw [e, Int.cast_neg, Int.cast_one, neg_one_mul, neg_one_mul]
    exact low_neg h
  · rw [e, Int.cast_one, one_mul, one_mul]
    exact h

/-- The denominator after dividing out the clearing factor is y. -/
structure Burst (c : Clock) (target : Nat) (r : Reading) (n k : Nat) (v b : Rat) (d : Int)
    (j f : Nat) (y : Rat) : Prop where
  distance : k = f + j*beat
  room : beat < f
  sum : c.echo beat*y = c.echo beat*b + ((flip j : Rat)*c.Z^f - c.Z^(k+beat))*v
  low : Low c.z (c.echo beat*y) 1
  exit : Expose target r n f (flip j*d)
    (((flip j : Rat)*v - ↑(flip j*d)*y)/y)

private def prior (c : Clock) (k j f : Nat) (v b : Rat) :=
  c.echo beat*b - ((flip j : Rat)*c.Z^(f+beat) + c.Z^(k+beat))*v

private theorem before (h : Head c k d v b) (j : Nat) (gap : 0 < f) :
    Head c f (-(flip j*d)) (-((flip j : Rat)*(c.echo beat*v))) (prior c k j f v b)
      1600 3200 := by
  have pos : 0 < beat := by have := beat_pos; omega
  have line : prior c k j f v b =
      (b + c.Z^beat*b) - (c.Z^(f+beat)*((flip j : Rat)*v) + c.Z^(k+beat)*v) := by
    unfold prior Clock.echo
    ring
  have u : Low c.z (c.echo beat*v) d := by
    rw [Clock.echo, add_mul, one_mul]
    exact low_more h.front (h.num.distant pos)
  refine ⟨gap, ?_, ?_, low_neg (low_flip u j), ?_, ((h.num.echo beat).flip j).neg, ?_⟩
  · have nz : flip j ≠ 0 := by rcases flip_sign j with e | e <;> omega
    exact neg_ne_zero.mpr (mul_ne_zero nz h.nonzero)
  · rw [abs_neg, abs_mul, flip_abs, one_mul]
    exact h.small
  · rw [line]
    exact low_less (low_more h.back (h.den.distant pos))
      (low_more ((h.num.flip j).distant (by omega)) (h.num.distant (by omega)))
  · rw [line]
    exact (h.den.add (h.den.shift beat)).sub
      (((h.num.flip j).shift (f+beat)).add (h.num.shift (k+beat)))

private theorem sweep (flash : Flash g target c r) (h : Head c k d v b)
    (gap : 0 < f) (dist : k = f + j*beat)
    (run : r (.band .reflection) n
      (c.Z^f * (-((flip j : Rat)*(c.echo beat*v))) / prior c k j f v b)) :
    ∃ i t a, Burst c target r n k v b d i t a := by
  induction f using Nat.strong_induction_on generalizing j with
  | h f ih =>
    let a := -((flip j : Rat)*(c.echo beat*v))
    let u := prior c k j f v b - c.Z^f*a
    have test := before h j gap
    have endAt : u = c.echo beat*b + ((flip j : Rat)*c.Z^f - c.Z^(k+beat))*v := by
      unfold u a prior Clock.echo
      rw [pow_add c.Z f]
      ring
    rcases flash test run with ⟨space, next⟩ | ⟨room, hit⟩
    · have low := beat_pos
      have back : prior c k (j+1) (f-beat) v b = u := by
        rw [prior, flip_more, Int.cast_neg, Nat.sub_add_cancel space.le, endAt]
        ring
      refine ih (f-beat) (by omega) (j := j+1) (by omega)
        (by rw [Nat.succ_mul]; omega) ?_
      rw [back, flip_more, Int.cast_neg, neg_mul]
      exact next
    · let y := u / c.echo beat
      have clear : c.echo beat*y = u := mul_div_cancel₀ _ (c.echo_ne beat)
      have lo : Low c.z u 1 := low_less test.back (test.num.distant gap)
      refine ⟨j, f, y, dist, (seed_high g).trans_le room, clear.trans endAt,
        by rw [clear]; exact lo, ?_⟩
      change Expose target r n f (- -(flip j*d)) ((-a + ↑(-(flip j*d))*u)/u) at hit
      have val : (-a + ↑(-(flip j*d))*u)/u =
          ((flip j : Rat)*v - ↑(flip j*d)*y)/y := by
        rw [← clear, Int.cast_neg, show -a = c.echo beat*((flip j : Rat)*v) by unfold a; ring]
        rw [show c.echo beat*((flip j : Rat)*v) + -↑(flip j*d)*(c.echo beat*y) =
          c.echo beat*((flip j : Rat)*v - ↑(flip j*d)*y) by ring]
        exact mul_div_mul_left _ _ (c.echo_ne beat)
      simpa only [neg_neg, val] using hit

theorem Flash.burst (flash : Flash g target c r) (h : Head c k d v b)
    (run : r (.band .reflection) n (c.Z^k*v/b)) :
    ∃ j f y, Burst c target r n k v b d j f y := by
  refine sweep flash h h.gap (j := 0) (by simp) ?_
  have den : prior c k 0 k v b = c.echo beat*b := by
    rw [prior, show flip 0 = -1 by rfl, Int.cast_neg, Int.cast_one]
    ring
  rw [den, show flip 0 = -1 by rfl, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg,
    mul_left_comm, mul_div_mul_left _ _ (c.echo_ne beat)]
  exact run

theorem Burst.single (h : Burst c target r n k v b d 0 f y) :
    k = f ∧ y = b - c.Z^k*v ∧ Expose target r n f (-d) ((-v + d*y)/y) := by
  have gap : k = f := by simpa using h.distance
  refine ⟨gap, mul_left_cancel₀ (c.echo_ne beat) ?_, ?_⟩
  · rw [h.sum, ← gap, show flip 0 = -1 by rfl, Int.cast_neg, Int.cast_one, pow_add]
    unfold Clock.echo
    ring
  · simpa only [show flip 0 = -1 by rfl, neg_one_mul, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul, sub_neg_eq_add] using h.exit

end Planar.Relay
