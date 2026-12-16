import Planar.ShuttleEnd

/-!
# Prices of pulse observations

Use a residue test on small integer digits to clear Laurent shifts. The resulting integer
polynomials have bounded mass independently of the number of reflections.
In particular they can also be read at a different, larger prime.
-/

namespace Planar.Relay
open Sieve Calendar

/-- The tick base need not be the base of the planar four-letter reader. -/
structure Clock where
  /-- One tick in the auxiliary local ring. -/
  z : R
  /-- The ring in which leading coefficients are compared. -/
  ring : Subring Rat
  mem : (z : Rat) ∈ ring
  clear : ∀ {d : Int}, |d| ≤ 1000 → ∀ a ∈ ring, (d : Rat) = z*a → d = 0
  pos : 0 < (z : Rat)

/-- A power of this rational records a gap in ticks. -/
abbrev Clock.Z (c : Clock) : Rat := c.z

/-- The actual congruence used to identify a digit. -/
def Minor (c : Clock) (x : Rat) (d : Int) := Low c.z x d c.ring

/-- The auxiliary prime supplies the small-digit test for a physical reader. -/
def Clock.localBase (z : R) (low : pole ∣ z) (pos : 0 < (z : Rat)) : Clock where
  z := z
  ring := localRing
  mem := z.property
  pos := pos
  clear := by
    intro d small a mem eq
    have line : pole^1 ∣ (d : R) := by
      rw [pow_one]
      exact low.trans ⟨⟨a, mem⟩, Subtype.ext (by push_cast; exact eq)⟩
    obtain ⟨m, hit⟩ := integral_dvd line
    have val : d = 51859*m := hit
    have bounds := abs_le.mp small
    omega

/-- A polynomial, not a Laurent polynomial, of bounded mass. -/
def Price (c : Clock) (v : Rat) (n : Int) : Prop :=
  ∃ x : R, (x : Rat) = v ∧ Cost c.z x n

variable {c : Clock} {x y : Rat} {d e n m : Int} {k : Nat}

theorem Clock.nz (c : Clock) : c.Z ≠ 0 := c.pos.ne'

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

theorem Price.in_ring (h : Price c x n) : x ∈ c.ring := by
  obtain ⟨a, rfl, cost⟩ := h
  induction cost with
  | literal d => rw [Subring.coe_intCast, ← Subring.coe_intCast c.ring]; exact Subtype.property _
  | delay _ ih => rw [Subring.coe_mul]; exact c.ring.mul_mem c.mem ih
  | add _ _ x y => rw [Subring.coe_add]; exact c.ring.add_mem x y
  | relax _ _ ih => exact ih

theorem Minor.in_ring (h : Minor c x d) : x ∈ c.ring := by
  obtain ⟨i, rfl⟩ := h
  exact c.ring.add_mem (by rw [← Subring.coe_intCast c.ring]; exact Subtype.property _) (c.ring.mul_mem c.mem i.property)

theorem Price.funded (h : Funded c.z x 800) (localAt : Minor c x d) : Price c x 800 := by
  obtain ⟨k, a, eq, cost⟩ := h
  have paid : Price c (c.Z^k*x) 800 := ⟨a, eq.symm, cost⟩
  clear eq a cost
  induction k with
  | zero => simpa only [pow_zero, one_mul] using paid
  | succ k ih =>
    obtain ⟨v, line, mass⟩ := paid
    obtain ⟨e, r, digit, bound, tail⟩ := mass.strip
    have val : c.Z * (c.Z^k*x) = e + c.Z*r := by
      rw [← mul_assoc, ← pow_succ', ← line, digit]
      push_cast; rfl
    have live : c.Z^k*x ∈ c.ring :=
      c.ring.mul_mem (c.ring.pow_mem c.mem _) localAt.in_ring
    have known := (show Price c r 800 from ⟨r, rfl, tail⟩).in_ring
    have empty : e = 0 :=
      c.clear (bound.trans (by decide)) _ (c.ring.sub_mem live known)
        (by linear_combination -val)
    have same : c.Z^k*x = r := mul_left_cancel₀ c.nz (by
      rw [val, empty, Int.cast_zero, zero_add])
    exact ih ⟨r, same.symm, tail⟩

theorem Price.distant (h : Price c x n) (pos : 0 < k) : Minor c (c.Z^k * x) 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact ⟨⟨_, (h.shift i).in_ring⟩, by rw [pow_succ', mul_assoc, Int.cast_zero, zero_add]⟩

theorem low_literal (c : Clock) (d : Int) : Minor c d d :=
  ⟨0, by simp⟩

theorem low_one (c : Clock) : Minor c 1 1 := by simpa using low_literal c 1

theorem low_neg (h : Minor c x d) : Minor c (-x) (-d) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨-i, by push_cast; ring⟩

theorem low_add (h : Minor c x d) (l : Minor c y e) : Minor c (x + y) (d + e) := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := l
  exact ⟨i + j, by push_cast; ring⟩

theorem low_more (h : Minor c x d) (l : Minor c y 0) : Minor c (x + y) d := by
  simpa only [add_zero] using low_add h l

theorem low_less (h : Minor c x d) (l : Minor c y 0) : Minor c (x - y) d := by
  rw [sub_eq_add_neg]
  exact low_more h (by simpa using low_neg l)

theorem low_ne (h : Minor c x 1) : x ≠ 0 := by
  obtain ⟨b, eq⟩ := h
  intro hx
  have e : (1 : Int) = 0 :=
    c.clear (by decide) _ (c.ring.neg_mem b.property) (by
      have line : (0 : Rat) = 1 + c.z * (b : Rat) := by simpa only [hx, Int.cast_one] using eq
      push_cast
      linear_combination -line)
  contradiction

/-- A test at the next nonzero digit. Costs are measured on the two
homogeneous coordinates before division. -/
structure Head (c : Clock) (k : Nat) (d : Int) (v b : Rat) (m : Int := 800)
    (n : Int := 800) : Prop where
  gap : 0 < k
  nonzero : d ≠ 0
  small : |d| < 100
  front : Minor c v d
  back : Minor c b 1
  num : Price c v m
  den : Price c b n

theorem Head.light (h : Head c k d x y) : Head c k d x y 1600 3200 :=
  { h with num := h.num.weaken (by decide), den := h.den.weaken (by decide) }

end Planar.Relay
