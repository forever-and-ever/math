import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two positive shears and a reciprocal

For odd q the reciprocal q/(2x) switches the parity of the reduced
denominator. Keeping one unpaired reciprocal at the end of a word
separates its two possible destinations.
-/

namespace MatrixMortality.ParityShears

/-- Reachability under addition of one and a second map, including zero moves. -/
inductive Reach (f : ℚ → ℚ) (x : ℚ) : ℚ → Prop where
  | start : Reach f x x
  | shift {y} : Reach f x y → Reach f x (y+1)
  | turn {y} : Reach f x y → Reach f x (f y)

/-- The involution interchanging the shear axes. -/
def flip (q : ℕ) (x : ℚ) : ℚ := q / (2*x)

/-- The lower shear with step 2/q. -/
def lower (q : ℕ) (x : ℚ) : ℚ := q*x / (q+2*x)

variable {q : ℕ} {x y : ℚ}

private theorem odd_top (h : ¬ Odd x.den) : Odd x.num.natAbs := by
  by_contra no
  have both := Nat.dvd_gcd (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp no))
    (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h))
  have one : 2 ∣ 1 := x.reduced.gcd_eq_one ▸ both
  omega

private theorem present (pos : 0 < x) : (x.num.natAbs : ℚ) / x.den = x := by
  have cast : (x.num.natAbs : ℤ) = x.num :=
    (Int.natCast_natAbs _).trans (abs_of_pos (Rat.num_pos.mpr pos))
  rw [← Int.cast_natCast, cast, Rat.num_div_den]

private theorem opposite (odd : Odd q) (pos : 0 < x) (next : 0 < y)
    (prod : 2*x*y = q) : Odd y.den ↔ ¬ Odd x.den := by
  have balance : 2*x.num.natAbs*y.num.natAbs = q*x.den*y.den := by
    have xd := x.den_pos
    have yd := y.den_pos
    have h : 2*((x.num.natAbs : ℚ)/x.den)*(y.num.natAbs/y.den) = q := by
      rw [present pos, present next, prod]
    have cleared : 2*(x.num.natAbs : ℚ)*y.num.natAbs = q*x.den*y.den := by
      rw [← h]
      field_simp
    exact_mod_cast cleared
  constructor
  · intro oy ox
    have even : Even (2*x.num.natAbs*y.num.natAbs) := by
      rw [mul_assoc]
      exact even_iff_two_dvd.mpr (dvd_mul_right _ _)
    have right : Even (q*x.den*y.den) := balance ▸ even
    exact Nat.not_odd_iff_even.mpr right ((odd.mul ox).mul oy)
  · intro ex
    by_contra ey
    obtain ⟨a, ha⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ex)
    obtain ⟨b, hb⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ey)
    have twice : x.num.natAbs*y.num.natAbs = 2*(q*a*b) := by
      refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
      calc
        _ = 2*x.num.natAbs*y.num.natAbs := by ring
        _ = q*x.den*y.den := balance
        _ = _ := by rw [ha, hb]; ring
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr ⟨_, twice⟩)
      ((odd_top ex).mul (odd_top ey))

private theorem positive (odd : Odd q) : 0 < q := by
  have rem := Nat.odd_iff.mp odd
  omega

private theorem switch (odd : Odd q) (pos : 0 < x) :
    Odd (flip q x).den ↔ ¬ Odd x.den := by
  have hq := positive odd
  exact opposite odd pos (by unfold flip; positivity) (by unfold flip; field_simp)

private theorem undo (hq : 0 < q) (pos : 0 < x) : flip q (flip q x) = x := by
  unfold flip
  field_simp

private theorem pair (hq : 0 < q) (pos : 0 < x) :
    flip q (flip q x + 1) = lower q x := by
  unfold flip lower
  field_simp

private theorem shear (odd : Odd q) (pos : 0 < x) (h : Reach (lower q) x y) :
    Reach (flip q) x y ∧ 0 < y ∧ (Odd y.den ↔ Odd x.den) := by
  have hq := positive odd
  induction h with
  | start => exact ⟨.start, pos, Iff.rfl⟩
  | shift _ ih =>
    obtain ⟨path, live, color⟩ := ih
    exact ⟨path.shift, by positivity, by simpa using color⟩
  | @turn z _ ih =>
    obtain ⟨path, live, color⟩ := ih
    rw [← pair hq live]
    have step : 0 < flip q z + 1 := by unfold flip; positivity
    refine ⟨path.turn.shift.turn, by unfold flip; positivity, ?_⟩
    rw [switch odd step]
    simp [switch odd live, color]

private theorem spare (odd : Odd q) (pos : 0 < x) (h : Reach (flip q) x y) :
    Reach (lower q) x y ∨ ∃ z, Reach (lower q) x z ∧ y = flip q z := by
  have hq := positive odd
  induction h with
  | start => exact .inl .start
  | shift _ ih =>
    rcases ih with path | ⟨z, path, rfl⟩
    · exact .inl path.shift
    · have live := (shear odd pos path).2.1
      refine .inr ⟨_, path.turn, ?_⟩
      rw [← pair hq live, undo hq (by unfold flip; positivity)]
  | turn _ ih =>
    rcases ih with path | ⟨z, path, rfl⟩
    · exact .inr ⟨_, path, rfl⟩
    · rw [undo hq (shear odd pos path).2.1]
      exact .inl path

/-- On positive inputs the only price of removing the involution is
matching the two denominator parities. -/
theorem erase (odd : Odd q) (pos : 0 < x) :
    Reach (lower q) x y ↔ Reach (flip q) x y ∧ (Odd y.den ↔ Odd x.den) := by
  constructor
  · intro h
    have out := shear odd pos h
    exact ⟨out.1, out.2.2⟩
  · rintro ⟨h, color⟩
    rcases spare odd pos h with path | ⟨z, path, rfl⟩
    · exact path
    · obtain ⟨_, live, same⟩ := shear odd pos path
      have bad := (switch odd live).symm.trans (color.trans same.symm)
      exact (iff_not_self bad.symm).elim

private theorem Reach.trans {f : ℚ → ℚ} {z : ℚ} (h : Reach f x y) (k : Reach f y z) :
    Reach f x z := by
  induction k with
  | start => exact h
  | shift _ ih => exact ih.shift
  | turn _ ih => exact ih.turn

private theorem shifts (f : ℚ → ℚ) (x : ℚ) (n : ℕ) : Reach f x (x+n) := by
  induction n with
  | zero => simpa using (Reach.start : Reach f x x)
  | succ n ih => simpa only [Nat.cast_succ, ← add_assoc] using ih.shift

private theorem lowers (live : 0 < q) (pos : 0 < x) (n : ℕ) :
    Reach (lower q) x (q*x / (q+2*n*x)) := by
  induction n with
  | zero =>
    have same : (q : ℚ)*x / (q+2*(↑(0 : ℕ) : ℚ)*x) = x := by
      push_cast
      field_simp
      ring
    rw [same]
    exact .start
  | succ n ih =>
    have same : lower q (q*x / (q+2*n*x)) = q*x / (q+2*(↑(n+1) : ℚ)*x) := by
      unfold lower
      push_cast
      field_simp
      ring
    rw [← same]
    exact ih.turn

/-- Before the final four-place exit, the first coordinate exceeds the
second by a multiple of q⁴. -/
def stage (q b t : ℕ) : ℚ := (b + (q : ℚ)^4*t)/b

private theorem strip {b u k : ℕ} (par : q = 2*k+1) (pos : 0 < b) :
    Reach (lower q) (stage q b (q^2*u)) (stage q (b+2*k*q^4*u) u) := by
  have hq : 0 < q := by omega
  have front := shifts (lower q) (stage q b (q^2*u)) (2*k)
  have live : 0 < stage q b (q^2*u) + ↑(2*k) := by unfold stage; positivity
  have back := lowers hq live k
  have same : (q : ℚ)*(stage q b (q^2*u) + ↑(2*k)) /
      (q+2*k*(stage q b (q^2*u) + ↑(2*k))) = stage q (b+2*k*q^4*u) u := by
    unfold stage
    rw [par]
    push_cast
    field_simp
    ring
  exact same ▸ front.trans back

private theorem drain (k : ℕ) (par : q = 2*k+1) (large : 1 < q) {b t : ℕ}
    (pos : 0 < b) (live : 0 < t) :
    ∃ c u, b ≤ c ∧ (¬ q^2 ∣ t → c = b ∧ u = t) ∧ c ≡ b [MOD q] ∧ ¬ q^2 ∣ u ∧
      Reach (lower q) (stage q b t) (stage q c u) ∧
      c + q^4*u ≤ b + q^4*t ∧ (q^2 ∣ t → q*(c + q^4*u) ≤ q*b + q^4*t) := by
  induction t using Nat.strong_induction_on generalizing b with
  | h t ih =>
    by_cases h : q^2 ∣ t
    · obtain ⟨s, hs⟩ := h
      have spos : 0 < s := Nat.pos_of_mul_pos_left (hs ▸ live : 0 < q^2*s)
      have lt : s < t := by
        rw [hs]
        exact lt_mul_of_one_lt_left spos (one_lt_pow₀ large (by decide))
      let d := b+2*k*q^4*s
      obtain ⟨c, u, cp, _, cd, last, path, cost, _⟩ := ih s lt (b := d) (by unfold d; omega) spos
      have step : d ≡ b [MOD q] := by
        have eq : d = b + q*(2*k*q^3*s) := by unfold d; ring
        rw [eq]
        simp [Nat.ModEq]
      have pay : q*(c + q^4*u) ≤ q*b + q^4*t := calc
        _ ≤ q*(d + q^4*s) := Nat.mul_le_mul_left _ cost
        _ = q*b + q^4*t := by unfold d; rw [hs, par]; ring
      have save : c + q^4*u ≤ b + q^4*t := by
        refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < q)
        rw [mul_add q b]
        exact pay.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _)
      exact ⟨c, u, (Nat.le_add_right _ _).trans cp, fun no => (no ⟨s, hs⟩).elim,
        cd.trans step, last, hs.symm ▸ (strip par pos).trans path, save, fun _ => pay⟩
    · exact ⟨b, t, le_rfl, fun _ => ⟨rfl, rfl⟩, .refl _, h, .start, le_rfl, fun d => (h d).elim⟩

/-- Convert proximity to minus one into a four-place exit at plus one.
A short exit is needed only if the input has fewer than six places. -/
theorem deep (odd : Odd q) (large : 1 < q) {a b t : ℕ} (pos : 0 < b)
    (entry : a + b = q^4*t) :
    ∃ c u, 0 < c ∧ c ≡ b [MOD q] ∧ ¬ q^2 ∣ u ∧
      Reach (lower q) ((a : ℚ)/b) (stage q c u) ∧
      ∀ f : ℕ, f < q^4 → (q^2 ∣ t ∨ (q-1)*(f+1) ≤ q^4) →
        (q-1)*(c + (f+1)*u) ≤ a + q*b := by
  obtain ⟨k, par⟩ := odd
  have live : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < q^4*t)
  obtain ⟨c, u, floor, fixed, cd, last, path, _, pay⟩ := drain k par large pos live
  have openGate : (a : ℚ)/b + 2 = stage q b t := by
    have eq : (a : ℚ) + b = (q : ℚ)^4*t := by exact_mod_cast entry
    unfold stage
    rw [← eq]
    field_simp
    ring
  have front : Reach (lower q) ((a : ℚ)/b) (stage q b t) := by
    rw [← openGate]
    simpa using shifts (lower q) ((a : ℚ)/b) 2
  refine ⟨c, u, pos.trans_le floor, cd, last, front.trans path, ?_⟩
  intro f bound offer
  have cheap : ∀ z, (q-1)*z + z = q*z := by
    intro z
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  by_cases h : q^2 ∣ t
  · have cut : c+(f+1)*u ≤ c+q^4*u := Nat.add_le_add_left (Nat.mul_le_mul_right u bound) c
    have upper := Nat.mul_le_mul_left (q-1) cut
    have bill := pay h
    have split := cheap (c + q^4*u)
    omega
  · rw [(fixed h).1, (fixed h).2]
    have bill := Nat.mul_le_mul_right t (offer.resolve_left h)
    rw [mul_add, ← mul_assoc (q-1) (f+1)]
    have base := cheap b
    omega

end MatrixMortality.ParityShears
