import MatrixMortality.ReturnBounds
import MatrixMortality.ReturnCalibration

/-!
# Uniform control of the unbounded return alphabet

Wait three is the reflection. Wait four has a two-place exception.
Every later wait has the same leading deviation from one, independent
of the incoming point and the waiting time.
-/

namespace MatrixMortality.ReturnHinge

open scoped Matrix

variable {q t d x z : ℚ} {s : Place q} {p : Hinge}

namespace Hinge.Tuned

theorem den_late (u : p.Tuned s) (f : p.Focus t d) (hx : x ∈ s.ring)
    {n : ℕ} (hn : 2 ≤ n) : Reads s 6 (p.lower x n) 1 := by
  have l1 : p.lower x 1 ∈ s.ring :=
    s.ring.add_mem s.ring.one_mem (s.ring.mul_mem u.edge.integral hx)
  have l2 : Reads s 6 (p.lower x 2) 1 := Reads.one
  have l3 := u.lower_four f hx
  have tail := u.gain_small.lower (show 6 ≤ 12 by decide)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 2 => exact l2
    | 3 => exact l3
    | 4 =>
      rw [p.lower_follows x 1]
      exact ((l3.sub (u.loss_small.mul l2)).add (tail.mul (Reads.exact_of l1))).alter
        (by ring)
    | m+5 =>
      rw [p.lower_follows x (m+2)]
      have a := ih (m+4) (by omega) (by omega)
      have b := ih (m+3) (by omega) (by omega)
      have c := ih (m+2) (by omega) (by omega)
      exact ((a.sub (u.loss_small.mul b)).add (tail.mul c)).alter (by ring)

private theorem vanishes (u : p.Tuned s) (f : p.Focus t d) (hx : x ∈ s.ring)
    {n : ℕ} (hn : 3 ≤ n) : Reads s 1 (p.upper x n) 0 := by
  have l2 : p.upper x 2 ∈ s.ring := s.ring.sub_mem u.offset.integral hx
  have l3 : Reads s 1 (p.upper x 3) 0 := by
    have ref := s.ring.sub_mem hx s.ring.one_mem
    have small := ((Reads.tail (s := s) 6).lower (show 1 ≤ 6 by decide)).mul
      (Reads.exact_of (s.ring.mul_mem ref s.half))
    exact (u.upper_four f (Reads.exact_of hx)).coarsen (by decide)
      (by simpa [div_eq_mul_inv] using small)
  have loss := u.loss_small.lower (show 1 ≤ 6 by decide)
  have gain := u.gain_small.lower (show 1 ≤ 12 by decide)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 3 => exact l3
    | 4 =>
      have small := ((Reads.tail (s := s) 6).lower (show 1 ≤ 6 by decide)).mul
        (Reads.exact_of (s.ring.neg_mem s.half))
      exact (u.upper_five f hx).coarsen (by decide) (by simpa [div_eq_mul_inv] using small)
    | 5 =>
      rw [p.upper_follows x 2]
      have a := ih 4 (by decide) (by decide)
      exact ((a.sub (loss.mul l3)).add (gain.mul (Reads.exact_of l2))).alter (by ring)
    | m+6 =>
      rw [p.upper_follows x (m+3)]
      have a := ih (m+5) (by omega) (by omega)
      have b := ih (m+4) (by omega) (by omega)
      have c := ih (m+3) (by omega) (by omega)
      exact ((a.sub (loss.mul b)).add (gain.mul c)).alter (by ring)

theorem num_late (u : p.Tuned s) (f : p.Focus t d) (hx : x ∈ s.ring)
    {n : ℕ} (hn : 4 ≤ n) : Reads s 7 (p.upper x n) (q^6*(-1/2)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => exact u.upper_five f hx
  | succ m ih =>
    rw [show 4+m.succ=m+2+3 by omega,p.upper_follows x (m+2)]
    have loss := u.loss_small.vanish (u.vanishes f hx (n := m+3) (by omega))
    have base : p.upper x (m+2) ∈ s.ring := by
      cases m with
      | zero => exact s.ring.sub_mem u.offset.integral hx
      | succ k => exact (u.vanishes f hx (by omega)).integral
    have gain := (u.gain_small.lower (show 7 ≤ 12 by decide)).mul (Reads.exact_of base)
    rw [show m+2+2=4+m by omega]
    exact (((ih (by omega)).sub loss).add gain).alter (by ring)

private theorem divide {n : ℕ} (u : p.Tuned s) (f : p.Focus t d) (hx : x ∈ s.ring)
    (hn : 2 ≤ n) (k : ℕ) {b : ℚ} (hb : b ∈ s.ring)
    (h : Reads s (k+1) (p.upper x n) (q^k*b)) :
    Reads s (k+1) (p.upper x n/p.lower x n) (q^k*b) := by
  have den := (u.den_late f hx hn).lower (show 1 ≤ 6 by decide)
  have inv := den.inv (by decide) one_ne_zero (by simp)
  rw [div_eq_mul_inv]
  exact (h.lead hb inv).alter (by ring)

theorem late (u : p.Tuned s) (f : p.Focus t d) (hx : x ∈ s.ring)
    {n : ℕ} (hn : 4 ≤ n) :
    Reads s 7 (p.upper x n/p.lower x n) (q^6*(-1/2)) :=
  u.divide f hx (by omega) 6 (by simpa [div_eq_mul_inv] using s.ring.neg_mem s.half)
    (u.num_late f hx hn)

theorem fourth (u : p.Tuned s) (f : p.Focus t d) {b : ℚ} (hx : Reads s 1 x b) :
    Reads s 7 (p.upper x 3/p.lower x 3) (q^6*((b-1)/2)) :=
  u.divide f hx.integral (by decide) 6
    (by rw [div_eq_mul_inv]; exact s.ring.mul_mem (s.ring.sub_mem hx.ref s.ring.one_mem) s.half)
    (u.upper_four f hx)

theorem fourth_fine (u : p.Tuned s) (f : p.Focus t d) {b : ℚ} (hb : b ∈ s.ring)
    (hx : Reads s 2 x (1+q*b)) :
    Reads s 8 (p.upper x 3/p.lower x 3) (q^7*((b+2)/2)) :=
  u.divide f hx.integral (by decide) 7
    (by rw [div_eq_mul_inv]; exact s.ring.mul_mem (s.ring.add_mem hb (by simp)) s.half)
    (u.upper_four_fine f hb hx)

end Hinge.Tuned

/-- Projective and arithmetic conclusion with an unrestricted wait ≥ 5. -/
theorem Hinge.Focus.tail (f : p.Focus t d) (r : p.Narrow) (u : p.Tuned s)
    (hx : x ≠ 0) (size : |x| ≤ 2) (localX : x ∈ s.ring)
    (read : p.v*z-p.b = t+d*(1-1/x)) {n : ℕ} (hn : 4 ≤ n) :
    ∃ y c : ℚ, |y| < 16 ∧ Reads s 7 y (q^6*(-1/2)) ∧ c ≠ 0 ∧
      p.letter (n+1) *ᵥ ray z = c • ray (p.h^2*(t+d)+p.b + p.h^2*d*y) := by
  obtain ⟨_,c,rfl,bound,nz,out⟩ :=
    f.later r.stable (r.aperture f size) hx read (n := n) (by omega)
  exact ⟨_,c,bound,u.late f localX hn,nz,out⟩

end MatrixMortality.ReturnHinge
