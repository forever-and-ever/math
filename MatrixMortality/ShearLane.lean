import MatrixMortality.CongruenceBlindOrbit

/-!
# A divisor path for shears of the same sign

At a negative line use a column (−a,g*b), with the numerator of the
lower shear split as f*g. An edge of scale D leaves the new height
small by taking a divisor of D*b minus that height. At the last edge
the divisor must also give the prescribed final numerator. The two
residue conditions agree modulo g.
-/

namespace MatrixMortality.ShearLane

open CongruenceBlindOrbit
open scoped Matrix

local notation "Plate" => Square₂ ℚ
local notation "U" => upperShear
local notation "L" => lowerShear

variable {S : Submonoid Plate} {f g q B D R a b c d h k : ℕ}

/-- The column at the negative line −a/(g*b). -/
def mark (g a b : ℕ) : Fin 2 → ℚ := ![-(a : ℚ), (g : ℚ)*b]

/-- An exact forward word, including its projective scale. -/
def Paid (S : Submonoid Plate) (g a b c d R : ℕ) : Prop :=
  ∃ W ∈ S, (R : ℚ) • (W *ᵥ mark g a b) = mark g c d

theorem Paid.trans (first : Paid S g a b h k D) (last : Paid S g h k c d R) :
    Paid S g a b c d (D*R) := by
  obtain ⟨X, hx, x⟩ := first
  obtain ⟨Y, hy, y⟩ := last
  refine ⟨Y*X, S.mul_mem hy hx, ?_⟩
  rw [Nat.cast_mul, mul_comm (D : ℚ), ← Matrix.mulVec_mulVec, ← smul_smul,
    ← Matrix.mulVec_smul, x, y]

private theorem spell (up : U (1 : ℚ) ∈ S) (down : L ((f : ℚ)*g/q) ∈ S)
    (factor : D ∣ q) (live : 0 < q) {m : ℕ}
    (lower : D*b = d + f*m*a) (upper : c ≡ D*a [MOD g*d]) (bound : c ≤ D*a) :
    Paid S g a b c d D := by
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' bound).mp upper
  have sum : D*a = c + g*d*n := by omega
  have hi : (D : ℚ)*a = c + (g : ℚ)*d*n := by exact_mod_cast sum
  have lo : (D : ℚ)*b = d + (f : ℚ)*m*a := by exact_mod_cast lower
  have den : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos factor live).ne'
  obtain ⟨j, hj⟩ := factor
  have eq : ((j*m : ℕ) : ℚ) * ((f : ℚ)*g/q) = (m : ℚ) * f*g/D := by
    have nj : (j : ℚ) ≠ 0 := by
      exact_mod_cast (show j ≠ 0 by rintro rfl; exact live.ne' (by simp [hj]))
    rw [hj, Nat.cast_mul, Nat.cast_mul]
    field_simp
  refine ⟨_, S.mul_mem (S.pow_mem up n) (S.pow_mem down (j*m)), ?_⟩
  rw [upperShear_pow, lowerShear_pow, mul_one, eq, ← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;> simp [mark, upperShear, lowerShear, dotProduct, Fin.sum_univ_two]
  · field_simp
    linear_combination -hi + n*g*lo
  · field_simp
    linear_combination g*lo

/-- An edge from b to d supplies a small divisor in each requested unit
class. The last edge uses e = d for the extra condition at the target. -/
structure Edge (f g q B D b d e : ℕ) : Prop where
  /-- Any permitted numerator fits below the scale. -/
  size : B ≤ D
  /-- The scale uses the given lower shear. -/
  factor : D ∣ q
  /-- After scaling the next residue is still a unit. -/
  clean : D.Coprime (g*d)
  /-- The quotient in the lower move and the small divisor giving it. -/
  supply : ∀ x : ℕ, x.Coprime (g*b*e) →
    ∃ r m : ℕ, 0 < r ∧ r ≤ B ∧ r.Coprime (g*d) ∧ r ≡ x [MOD g*b*e] ∧
      D*b = d + f*m*r

/-- A nonempty chain after the initial lower move, indexed by the
first height and the product of scales. -/
inductive Lane (f g q B c d : ℕ) : ℕ → ℕ → Prop where
  | last {b D : ℕ} (edge : Edge f g q B D b d d) (split : b.Coprime d)
      (target : c ≤ D) : Lane f g q B c d b D
  | step {b h D R : ℕ} (edge : Edge f g q B D b h 1)
      (tail : Lane f g q B c d h R) : Lane f g q B c d b (D*R)

private theorem matchEnd {x : ℕ} (split : b.Coprime d) (clean : D.Coprime (g*d))
    (start : x.Coprime (g*b)) (finish : c.Coprime (g*d)) (same : D*x ≡ c [MOD g]) :
    ∃ z : ℕ, z.Coprime (g*b*d) ∧ z ≡ x [MOD g*b] ∧ c ≡ D*z [MOD g*d] := by
  obtain ⟨w, zero, endMark⟩ := Nat.chineseRemainder clean 0 c
  obtain ⟨u, hu⟩ := Nat.modEq_zero_iff_dvd.mp zero
  have last : D*u ≡ c [MOD g*d] := hu ▸ endMark
  have agree : x ≡ u [MOD (g*b).gcd (g*d)] := by
    rw [Nat.gcd_mul_left, split.gcd_eq_one, mul_one]
    have unit := clean.of_dvd_right (dvd_mul_right g d)
    exact Nat.ModEq.cancel_left_of_coprime unit.symm.gcd_eq_one
      (same.trans (Nat.ModEq.of_mul_right d last).symm)
  obtain ⟨z, left, right⟩ := Nat.chineseRemainder' agree
  have eq := (right.mul_left D).trans last
  have one : z.Coprime (g*b) := left.gcd_eq.trans start.gcd_eq_one
  have two : (D*z).Coprime (g*d) := eq.gcd_eq.trans finish.gcd_eq_one
  have three : z.Coprime d :=
    (Nat.coprime_mul_iff_left.mp two).2.of_dvd_right (dvd_mul_left d g)
  exact ⟨z, one.mul_right three, left, eq.symm⟩

/-- A lane realizes every incoming unit class compatible with its endpoint. -/
theorem Lane.join (path : Lane f g q B c d b R) (live : 0 < q)
    (target : c.Coprime (g*d)) (up : U (1 : ℚ) ∈ S)
    (down : L ((f : ℚ)*g/q) ∈ S) {x : ℕ}
    (start : x.Coprime (g*b)) (same : R*x ≡ c [MOD g]) :
    ∃ r : ℕ, 0 < r ∧ r ≤ B ∧ r ≡ x [MOD g*b] ∧ Paid S g r b c d R := by
  induction path generalizing x with
  | @last b D edge split small =>
    obtain ⟨z, clean, left, right⟩ := matchEnd split edge.clean start target same
    obtain ⟨r, m, pos, size, _, hit, lo⟩ := edge.supply z clean
    have both : r ≡ z [MOD b * (g*d)] := by rwa [show b*(g*d) = g*b*d by ring]
    have hi := right.trans ((Nat.ModEq.of_mul_left b both).mul_left D).symm
    have le := small.trans (Nat.le_mul_of_pos_right D pos)
    exact ⟨r, pos, size, (Nat.ModEq.of_mul_right d hit).trans left,
      spell up down edge.factor live lo hi le⟩
  | @step b h D R edge _ ih =>
    obtain ⟨r, m, pos, size, unit, hit, lo⟩ := edge.supply x (by simpa using start)
    have first : r ≡ x [MOD g*b] := by simpa using hit
    have next : R*(D*r) ≡ c [MOD g] := by
      rw [← mul_assoc, mul_comm R]
      exact ((Nat.ModEq.of_mul_right b first).mul_left _).trans same
    obtain ⟨u, _, limit, hi, tail⟩ := ih (edge.clean.mul_left unit) next
    have le := (limit.trans edge.size).trans (Nat.le_mul_of_pos_right D pos)
    exact ⟨r, pos, size, first,
      (spell up down edge.factor live lo hi le).trans tail⟩

/-- Attach the first scale and lower move. All powers use forward letters. -/
theorem Lane.cross (path : Lane f g q B c d h R) (live : 0 < q)
    (target : c.Coprime (g*d)) (up : U (1 : ℚ) ∈ S)
    (down : L ((f : ℚ)*g/q) ∈ S) (pos : 0 < a) (large : B ≤ D)
    (factor : D ∣ q) {m : ℕ} (lo : D*b = h + f*m*a)
    (start : (D*a).Coprime (g*h)) (same : D*R*a ≡ c [MOD g]) :
    Paid S g a b c d (D*R) := by
  have compat : R*(D*a) ≡ c [MOD g] := by rwa [← mul_assoc, mul_comm R]
  obtain ⟨r, _, size, hi, tail⟩ := path.join live target up down start compat
  have le := (size.trans large).trans (Nat.le_mul_of_pos_right D pos)
  exact (spell up down factor live lo hi le).trans tail

end MatrixMortality.ShearLane
