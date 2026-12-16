import MatrixMortality.ReturnFaces
import MatrixMortality.ReturnSpelling

/-!
# The signed power at a reset

This congruence holds with no size assumption on the accumulated
exponent. Its real magnitude is estimated separately.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x y : ℚ} {g : Dial q} {s : Place q} {e : ℤ}

/-- Propagate a law both ways from exponent zero. -/
theorem walkInt {P : ℤ → Prop} (zero : P 0) (step : ∀ j, P j ↔ P (j+1)) (i : ℤ) :
    P i := by
  have pos (m : ℕ) : P m ∧ P (-(m:ℤ)) := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [Nat.cast_succ]
      exact ⟨(step _).mp ih.1,(step _).mpr (by simpa using ih.2)⟩
  rcases le_total 0 i with h|h
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (pos n).1
  · obtain ⟨n,eq⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h)
    simpa only [← eq,neg_neg] using (pos n).2

/-- The constant term of the signed power. -/
def turn (e : ℤ) : ℤ := if e%2=0 then 1 else -1

theorem turn_sign (e : ℤ) : turn e = 1 ∨ turn e = -1 := by
  unfold turn
  split
  · exact .inl rfl
  · exact .inr rfl

theorem turn_next (e : ℤ) : turn (e+1) = -turn e := by
  unfold turn
  split <;> split <;> omega

theorem turn_sq (e : ℤ) : turn e * turn e = 1 := by
  rcases turn_sign e with h|h <;> rw [h] <;> decide

theorem turn_abs (e : ℤ) : (turn e).natAbs = 1 := by
  rcases turn_sign e with h|h <;> rw [h] <;> decide

theorem power_zero (e : ℤ) : power e 0 = turn e := by simp [power,turn]

/-- Through degree nine the perturbation enters only linearly. -/
def swing (q : ℚ) (e : ℤ) : ℚ := turn e-q^8*(turn e*e:ℤ)

theorem Place.cast (s : Place q) (z : ℤ) : (z:ℚ) ∈ s.ring := by simp

theorem swing_mem (s : Place q) (e : ℤ) : swing q e ∈ s.ring :=
  s.ring.sub_mem (by simp) (s.ring.mul_mem (s.ring.pow_mem s.small 8) (s.cast _))

theorem Dial.Armed.next (a : g.Armed s) (e : ℤ) :
    Reads s 10 (g.v*swing q e) (swing q (e+1)) := by
  have correction := s.ring.mul_mem (s.ring.pow_mem s.small 6)
    (s.ring.neg_mem (s.cast (turn e*e)))
  refine (a.toggle.mul (Reads.exact_of (swing_mem s e))).trans
    ⟨swing_mem s _,_,correction,?_⟩
  rw [swing,swing,turn_next]
  push_cast
  ring

theorem Dial.Armed.power (f : g.Fit s) (a : g.Armed s) (e : ℤ) :
    Reads s 10 (g.v^e) (swing q e) := by
  refine walkInt (P := fun i => Reads s 10 (g.v^i) (swing q i)) ?_ ?_ e
  · simpa [swing,turn] using (Reads.one (s := s) (n := 10))
  · intro i
    rw [zpow_add₀ f.vneg.ne,zpow_one,mul_comm]
    have c : Reads s 10 g.v g.v := Reads.exact_of f.localV.integral
    constructor
    · intro h
      exact (c.mul h).trans (a.next i)
    · intro h
      have inv := (f.localV.inv (by decide) (by norm_num) (by norm_num)).integral
      have val := (h.trans (a.next i).symm).div c (by decide) f.vneg.ne inv
      simpa only [mul_div_cancel_left₀ _ f.vneg.ne] using val

theorem Dial.Armed.lead (f : g.Fit s) (a : g.Armed s) (e : ℤ) :
    Reads s 8 (g.v^e) (turn e) := by
  exact (a.power f e).coarsen (by decide)
    ⟨by simp,_,s.ring.neg_mem (s.cast (turn e*e)),by rw [swing]; ring⟩

theorem Signs.spin {m : ℕ} (h : Signs s m x) (e : ℤ) :
    Signs s m ((turn e:ℚ)*x) := by
  rcases turn_sign e with eq|eq
  · simpa [eq] using h
  · simpa [eq] using h.negate

theorem Dial.Armed.signs (f : g.Fit s) (a : g.Armed s) (e : ℤ)
    (h : Signs s 8 x) : Signs s 8 (g.v^e*x) :=
  (h.spin e).copy ((a.lead f e).mul (Reads.exact_of h.integral))

end MatrixMortality.ReturnHinge
