import Planar.ShuttleEnd

/-!
# Prices of pulse observations

Use the auxiliary prime to clear Laurent shifts. The resulting integer
polynomials have bounded mass independently of the number of reflections.
In particular they can also be read at a different, larger prime.
-/

namespace Planar.Relay
open Sieve Calendar

/-- The tick base need not be the base of the planar four-letter reader. -/
structure Clock where
  /-- One tick in the auxiliary local ring. -/
  z : R
  low : pole ∣ z
  pos : 0 < (z : Rat)

/-- A power of this rational records a gap in ticks. -/
abbrev Clock.Z (c : Clock) : Rat := c.z

/-- A polynomial, not a Laurent polynomial, of bounded mass. -/
def Price (c : Clock) (v : Rat) (n : Int) : Prop :=
  ∃ x : R, (x : Rat) = v ∧ Cost c.z x n

variable {c : Clock} {x y : Rat} {d e n m : Int} {k : Nat}

theorem Clock.nz (c : Clock) : c.Z ≠ 0 := c.pos.ne'

theorem Clock.local_ne (c : Clock) : c.z ≠ 0 := by
  intro h
  exact c.nz (by change (c.z : Rat) = 0; rw [h, Subring.coe_zero])

theorem Price.literal (d : Int) : Price c d |d| :=
  ⟨d, Subring.coe_intCast _ d, .literal d⟩

theorem Price.one : Price c 1 1 := by simpa using Price.literal (c := c) 1

theorem Price.zero : Price c 0 0 := by simpa using Price.literal (c := c) 0

theorem Price.weaken (h : Price c x n) (le : n ≤ m) : Price c x m := by
  obtain ⟨a, eq, cost⟩ := h
  exact ⟨a, eq, cost.relax le⟩

theorem Price.shift (h : Price c x n) (k : Nat) : Price c (c.Z^k * x) n := by
  obtain ⟨a, rfl, cost⟩ := h
  exact ⟨_, by rw [Subring.coe_mul, Subring.coe_pow], cost.shift k⟩

theorem Price.power (c : Clock) (k : Nat) : Price c (c.Z^k) 1 := by
  simpa only [mul_one] using Price.one.shift (c := c) k

theorem Price.add (h : Price c x n) (g : Price c y m) : Price c (x + y) (n + m) := by
  obtain ⟨a, rfl, left⟩ := h
  obtain ⟨b, rfl, right⟩ := g
  exact ⟨_, Subring.coe_add _ a b, left.add right⟩

theorem Price.neg (h : Price c x n) : Price c (-x) n := by
  obtain ⟨a, rfl, cost⟩ := h
  have opposite {a : R} {t : Int} (s : Cost c.z a t) : Cost c.z (-a) t := by
    induction s with
    | literal d => simpa only [Int.cast_neg, abs_neg] using Cost.literal (z := c.z) (-d)
    | delay _ ih => simpa only [mul_neg] using ih.delay
    | add _ _ left right => simpa only [neg_add] using left.add right
    | relax _ le ih => exact ih.relax le
  exact ⟨_, Subring.coe_neg _ a, opposite cost⟩

theorem Price.sub (h : Price c x n) (g : Price c y m) : Price c (x - y) (n + m) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Price.funded (h : Funded c.z x 800) (localAt : Low c.z x d) : Price c x 800 := by
  obtain ⟨k, a, eq, cost⟩ := h
  obtain ⟨b, line⟩ := localAt
  have val : ((d + c.z*b : R) : Rat) = x := by rw [line]; push_cast; rfl
  have same : a = c.z^k * (d + c.z*b) := Subtype.ext <| by
    rw [Subring.coe_mul, Subring.coe_pow, val, eq]
  exact ⟨_, val, Cost.clear c.local_ne c.low (same ▸ cost) (by decide)⟩

theorem Price.in_ring (h : Price c x n) : x ∈ localRing := by
  obtain ⟨a, rfl, _⟩ := h
  exact a.property

theorem Price.distant (h : Price c x n) (pos : 0 < k) : Low c.z (c.Z^k * x) 0 := by
  obtain ⟨u, rfl, _⟩ := h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact ⟨c.z^i * u, by rw [pow_succ', mul_assoc, Int.cast_zero, zero_add]; push_cast; rfl⟩

theorem low_literal (c : Clock) (d : Int) : Low c.z d d :=
  ⟨0, by simp⟩

theorem low_one (c : Clock) : Low c.z 1 1 := by simpa using low_literal c 1

theorem low_neg (h : Low c.z x d) : Low c.z (-x) (-d) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨-i, by push_cast; ring⟩

theorem low_add (h : Low c.z x d) (l : Low c.z y e) : Low c.z (x + y) (d + e) := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := l
  exact ⟨i + j, by push_cast; ring⟩

theorem low_more (h : Low c.z x d) (l : Low c.z y 0) : Low c.z (x + y) d := by
  simpa only [add_zero] using low_add h l

theorem low_less (h : Low c.z x d) (l : Low c.z y 0) : Low c.z (x - y) d := by
  rw [sub_eq_add_neg]
  exact low_more h (by simpa using low_neg l)

theorem low_ne (h : Low c.z x 1) : x ≠ 0 := by
  obtain ⟨b, eq⟩ := h
  intro hx
  have e : (1 : R) = c.z * -b := Subtype.ext <| by
    have line : (0 : Rat) = 1 + c.z * (b : Rat) := by simpa only [hx, Int.cast_one] using eq
    push_cast
    linear_combination -line
  exact pole_one (c.low.trans ⟨_, e⟩)

/-- A test at the next nonzero digit. Costs are measured on the two
homogeneous coordinates before division. -/
structure Head (c : Clock) (k : Nat) (d : Int) (v b : Rat) (m : Int := 800)
    (n : Int := 800) : Prop where
  gap : 0 < k
  nonzero : d ≠ 0
  small : |d| < 100
  front : Low c.z v d
  back : Low c.z b 1
  num : Price c v m
  den : Price c b n

theorem Head.light (h : Head c k d x y) : Head c k d x y 1600 3200 :=
  { h with num := h.num.weaken (by decide), den := h.den.weaken (by decide) }

end Planar.Relay
