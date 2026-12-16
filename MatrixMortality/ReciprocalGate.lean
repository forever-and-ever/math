import MatrixMortality.ReciprocalDigits

/-!
# A reciprocal enforces a local test and a length bound

For A = P + B^m F, the first 2m digits of -P²/A spell -P + B^m F.
The very next digit contains a square. A small alphabet cannot absorb it.
-/

namespace MatrixMortality.Reciprocal

/-- The variable exponents in the regular language of denominators. -/
structure Mask where
  /-- Distance to the input mark. -/
  a : ℕ
  /-- Proposed row length. -/
  n : ℕ
  /-- Proposed sum of the two spacings. -/
  u : ℕ
  /-- Starting position of the guessed windows. -/
  m : ℕ
  pos : 0 < a
  an : a < n
  nu : n < u
  um : u < m

namespace Mask

variable (s : Mask)

/-- Value of the signed header polynomial at the given base. -/
def value (B : ℤ) := 1 - B^s.a + B^s.n - B^s.u

/-- Apply the four header taps before evaluating at any base. -/
def act (f : Tape) : Tape := f - delay s.a f + delay s.n f - delay s.u f

/-- Discrepancy of the linearized reciprocal equation. -/
def defect (y f : Tape) := s.act (s.act y) + s.act head - delay s.m f

/-- First correction term in the reciprocal equation. -/
def fault (f : Tape) := (f 0 ^ 2) • delay (2*s.m) head

theorem m_pos : 0 < s.m := s.pos.trans (s.an.trans (s.nu.trans s.um))

variable {B F Z : ℤ} {l : ℕ} {y f : Tape}

theorem unit (B : ℤ) : 1 ≡ s.value B [ZMOD B] := by
  have vanishes (r : ℕ) (pos : 0 < r) : B^r ≡ 0 [ZMOD B] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_pow_self B pos.ne')
  have a := vanishes s.a s.pos
  have n := vanishes s.n (s.pos.trans s.an)
  have u := vanishes s.u (s.pos.trans (s.an.trans s.nu))
  simpa [value] using ((((Int.ModEq.refl (1 : ℤ)).sub a).add n).sub u).symm

theorem action (h : Trace B l Z y) : Trace B l (s.value B * Z) (s.act y) := by
  rw [value, sub_mul, add_mul, sub_mul, one_mul]
  exact ((h.sub (h.delay s.a)).add (h.delay s.n)).sub (h.delay s.u)

theorem difference (r : Trace B l Z y) (t : Trace B l F f) :
    Trace B l ((s.value B)^2 * Z + s.value B - B^s.m * F) (s.defect y f) := by
  rw [sq, mul_assoc]
  exact (((s.action (s.action r)).add
    (by simpa using s.action (Trace.head B l))).sub (t.delay s.m))

theorem correction (B : ℤ) (l : ℕ) (f : Tape) :
    Trace B l (B^(2*s.m) * (f 0)^2) (s.fault f) := by
  rw [mul_comm, fault]
  simpa only [mul_one] using
    ((Trace.head B l).delay (2*s.m)).scale (f 0 ^ 2)

private theorem expansion (d : 0 < l) (le : l ≤ 2*s.m+1)
    (r : B^l ∣ (s.value B + B^s.m*F)*Z+1) (t : Trace B l F f) :
    B^l ∣ (s.value B)^2 * Z + s.value B - B^s.m * F + B^(2*s.m) * (f 0)^2 := by
  let P := s.value B
  let X := B^s.m * F
  have unitA : 1 ≡ P+X [ZMOD B] := by
    have small : 0 ≡ X [ZMOD B] :=
      (Int.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (dvd_pow_self B s.m_pos.ne') F)).symm
    simpa only [add_zero] using (s.unit B).add small
  have first : B ∣ Z+1 := by
    have eq := (unitA.mul_right Z).add (Int.ModEq.refl 1)
    rw [one_mul] at eq
    exact eq.dvd_iff.mpr ((dvd_pow_self B d.ne').trans r)
  have extra : B ∣ F^2 * Z + (f 0)^2 := by
    have neg : Z ≡ -1 [ZMOD B] := by
      rw [Int.modEq_iff_dvd]
      rw [show -1-Z = -(Z+1) by ring]
      exact dvd_neg.mpr first
    have e := (((t.first d).pow 2).mul neg).add (Int.ModEq.refl (f 0 ^ 2))
    rw [mul_neg_one, neg_add_cancel] at e
    exact Int.modEq_zero_iff_dvd.mp e
  have pay : B^l ∣ B^(2*s.m) * (F^2 * Z + (f 0)^2) := by
    refine (pow_dvd_pow B le).trans ?_
    rw [pow_succ]
    exact mul_dvd_mul_left _ extra
  have main := dvd_mul_of_dvd_right r (P-X)
  convert! dvd_add main pay using 1
  unfold X P
  rw [two_mul, pow_add]
  ring

theorem converse (le : l ≤ 2*s.m)
    (h : B^l ∣ (s.value B)^2 * Z + s.value B - B^s.m * F) :
    B^l ∣ (s.value B + B^s.m*F)*Z+1 := by
  have co : IsCoprime B (s.value B) := by
    obtain ⟨k, e⟩ := (s.unit B).dvd
    exact ⟨-k, 1, by rw [neg_mul, mul_comm k B, ← e]; ring⟩
  refine (show IsCoprime (B^l) (s.value B ^ 2) from co.pow_left.pow_right).dvd_of_dvd_mul_left ?_
  have big := dvd_mul_of_dvd_right h (s.value B + B^s.m * F)
  have tail := dvd_mul_of_dvd_left (pow_dvd_pow B le) (F^2)
  convert! dvd_add big tail using 1
  rw [two_mul, pow_add]
  ring

private theorem limit {g : Tape} {R : ℤ} {i : ℕ} (h : ∀ j < l, |g j| ≤ R)
    (lt : i < l) (r : ℕ) : |delay r g i| ≤ R := by
  rw [delay]
  split
  next _ => exact h _ (by omega)
  next _ => exact (abs_zero.trans_le ((abs_nonneg _).trans (h i lt)))

theorem controlled {g : Tape} {R : ℤ} (h : ∀ j < l, |g j| ≤ R) :
    ∀ j < l, |s.act g j| ≤ 4*R := by
  intro i lt
  have a := abs_le.mp (limit h lt s.a)
  have n := abs_le.mp (limit h lt s.n)
  have u := abs_le.mp (limit h lt s.u)
  have k := abs_le.mp (h i lt)
  simp only [act, Pi.add_apply, Pi.sub_apply, abs_le]
  omega

/-- Bounds that prohibit carries and make the square detectable. -/
def Budget (B : ℤ) (l : ℕ) (y f : Tape) : Prop :=
  ∃ R : ℤ, (∀ i < l, |y i| ≤ R) ∧ (∀ i < l, |f i| ≤ 16*R) ∧
    32*R+4 < f 0 ^ 2 ∧ f 0 ^ 2 + (32*R+4) < B

private theorem margin (ok : Budget B l y f) (i : ℕ) (lt : i < l) :
    |s.defect y f i| < f 0 ^ 2 ∧ |s.defect y f i| + f 0 ^ 2 < B := by
  obtain ⟨R, yr, fr, lo, hi⟩ := ok
  have a := abs_le.mp (s.controlled (s.controlled yr) i lt)
  have one : ∀ j < l, |head j| ≤ 1 := by
    intro j _
    simp only [head]
    split <;> norm_num
  have b := abs_le.mp (s.controlled one i lt)
  have c := abs_le.mp (limit fr lt s.m)
  have base : |s.defect y f i| ≤ 32*R+4 := by
    simp only [defect, Pi.add_apply, Pi.sub_apply, abs_le]
    omega
  omega

private theorem fault_at (f : Tape) (i : ℕ) :
    s.fault f i = if i = 2*s.m then f 0 ^ 2 else 0 := by
  simp only [fault, delay, head, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> omega

/-- A bounded prefix cannot reach the square term. Below it, the
reciprocal test is exactly the digitwise stencil, in both directions. -/
theorem gate (r : Trace B l Z y) (t : Trace B l F f) (ok : Budget B l y f) :
    B^l ∣ (s.value B + B^s.m*F)*Z+1 ↔ l ≤ 2*s.m ∧ ∀ i < l, s.defect y f i = 0 := by
  constructor
  · intro congr
    by_cases pos : 0 < l
    · let k := min l (2*s.m+1)
      have le : k ≤ l := min_le_left _ _
      have edge : k ≤ 2*s.m+1 := min_le_right _ _
      have d := s.difference (r.shorten le) (t.shorten le)
      have vanish := s.expansion (lt_min pos (by omega)) edge
        ((pow_dvd_pow B le).trans congr) (t.shorten le)
      have small (i : ℕ) (lt : i < k) : |(s.defect y f + s.fault f) i| < B := by
        have bound := (s.margin ok i (lt.trans_le le)).2
        rw [Pi.add_apply, s.fault_at]
        refine (abs_add_le _ _).trans_lt ?_
        split
        next _ => rwa [abs_of_nonneg (sq_nonneg (f 0))]
        next _ => rw [abs_zero]; exact lt_of_le_of_lt (by have := sq_nonneg (f 0); omega) bound
      have nz := abs_nonneg _ |>.trans_lt (small 0 (lt_min pos (by omega)))
      have zero := (d.add (s.correction B k f)).clear nz.ne' vanish small
      have stop : l ≤ 2*s.m := by
        by_contra! over
        have bad := zero (2*s.m) (lt_min over (by omega))
        rw [Pi.add_apply, s.fault_at, if_pos rfl] at bad
        have strict := abs_lt.mp (s.margin ok _ over).1
        omega
      refine ⟨stop, fun i lt => ?_⟩
      have eq := zero i (lt_min lt (by omega))
      rwa [Pi.add_apply, s.fault_at, if_neg (by omega), add_zero] at eq
    · exact ⟨by omega, fun i lt => by omega⟩
  · rintro ⟨le, clear⟩
    exact s.converse le ((s.difference r t).dvd clear)

end Mask

end MatrixMortality.Reciprocal
