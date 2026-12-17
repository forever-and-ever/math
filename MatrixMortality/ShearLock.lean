import MatrixMortality.ShearTurn

/-!
# Aligning two bottom rows

Two different products with the same final denominator can enclose a translation.
The side payments are lower shears. One further large payment must be possible
on the reversed product; no pure lower shear is assumed at the outset.
-/

namespace MatrixMortality.ShearLock

open CongruenceBlindOrbit

local notation "Plate" => Square₂ ℚ
local notation "U" => upperShear
local notation "L" => lowerShear

variable {A B : Plate} {S : Submonoid Plate} {I J : AddSubgroup ℚ} {σ K p x : ℚ}

/-- A determinant-one matrix with nonzero bottom right entry has a unique
upper-diagonal-lower decomposition. Only the forward equality is needed. -/
private theorem split (det : A.det = 1) (nz : A 1 1 ≠ 0) :
    A = U (A 0 1 / A 1 1) * !![(A 1 1)⁻¹, 0; 0, A 1 1] * L (A 1 0 / A 1 1) := by
  have identity := Matrix.det_fin_two A |>.symm.trans det
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperShear, lowerShear, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
    linear_combination identity
  · field_simp
  · field_simp

/-- The equal denominators cancel, even if the two upper ratios disagree. -/
theorem align (x : ℚ) (left : A.det = 1) (right : B.det = 1)
    (equal : A 1 1 = B 1 1) (nz : A 1 1 ≠ 0) :
    ShearTurn.flip A * U (x / A 1 1 ^ 2 - A 0 1 / A 1 1 - B 0 1 / B 1 1) * B =
      L (A 1 0 / A 1 1) * U x * L (B 1 0 / B 1 1) := by
  have rev (r d s : ℚ) :
      ShearTurn.flip (U r * !![d⁻¹, 0; 0, d] * L s) = L s * !![d, 0; 0, d⁻¹] * U r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ShearTurn.flip, upperShear, lowerShear, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have diag (d : ℚ) (hd : d ≠ 0) :
      !![d, 0; 0, d⁻¹] * U (x / d ^ 2) * !![d⁻¹, 0; 0, d] = U x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperShear, Matrix.mul_apply, Fin.sum_univ_two, hd]
    field_simp
  have combine (r t z : ℚ) : U r * U (z-r-t) * U t = U z := by
    rw [upperShear_mul, upperShear_mul, show r + (z-r-t) + t = z by abel]
  have nz' : B 1 1 ≠ 0 := equal ▸ nz
  conv_lhs =>
    arg 1
    arg 1
    rw [split left nz, rev]
  conv_lhs =>
    arg 2
    rw [split right nz']
  rw [← equal]
  simp only [mul_assoc]
  rw [← mul_assoc (U _), ← mul_assoc (U _ * U _), combine,
    ← mul_assoc _ (U _), ← mul_assoc (_ * U _), diag _ nz]

/-- Arithmetic input for one specified middle parameter. Only the left end
needs the option of appending a large lower shear in reverse order. -/
def Match (S : Submonoid Plate) (J : AddSubgroup ℚ) (σ K x : ℚ) : Prop :=
  ∃ A B : Plate, A.det = 1 ∧ B.det = 1 ∧ A 1 1 = B 1 1 ∧ A 1 1 ≠ 0 ∧
    A 1 0 / A 1 1 ∈ J ∧ B 1 0 / B 1 1 ∈ J ∧
    σ * (A 1 0 / A 1 1) < 1 ∧ σ * (B 1 0 / B 1 1) < 1 ∧
    (∀ t ∈ J, K < σ * t → L t * ShearTurn.flip A ∈ S) ∧
    U (x / A 1 1 ^ 2 - A 0 1 / A 1 1 - B 0 1 / B 1 1) ∈ S ∧ B ∈ S

private theorem Match.pay (h : Match S J σ K x) (r : ℚ) (hr : r ∈ J)
    (price : K + 1 < σ * r) :
    ∃ b ∈ J, σ * b < 1 ∧ L r * U x * L b ∈ S := by
  obtain ⟨A,B,a,b,eq,nz,ja,jb,sa,sb,left,middle,right⟩ := h
  have cost := left _ (J.sub_mem hr ja) (by rw [mul_sub]; linarith)
  refine ⟨_, jb, sb, ?_⟩
  have paid := S.mul_mem (S.mul_mem cost middle) right
  rw [mul_assoc, mul_assoc, ← mul_assoc (ShearTurn.flip A), align x a b eq nz, ← mul_assoc,
    ← mul_assoc, lowerShear_mul, sub_add_cancel] at paid
  exact paid

/-- The match at zero supplies the missing unaccompanied lower tail. -/
theorem Match.tail (h : Match S J σ K 0) (t : ℚ) (ht : t ∈ J)
    (price : K + 2 < σ * t) : L t ∈ S := by
  obtain ⟨A,B,a,b,eq,nz,ja,jb,sa,sb,left,middle,right⟩ := h
  have cost := left _ (J.sub_mem (J.sub_mem ht ja) jb) (by simp only [mul_sub]; linarith)
  have paid := S.mul_mem (S.mul_mem cost middle) right
  rw [mul_assoc, mul_assoc, ← mul_assoc (ShearTurn.flip A), align 0 a b eq nz,
    show U (0 : ℚ) = 1 by decide, mul_one, lowerShear_mul, lowerShear_mul,
    show t - A 1 0 / A 1 1 - B 1 0 / B 1 1 + (A 1 0 / A 1 1 + B 1 0 / B 1 1) = t
      by abel] at paid
  exact paid

theorem enclose (fund : ∀ y ∈ I, Match S J σ K y) (hx : x ∈ I)
    {r t : ℚ} (hr : r ∈ J) (ht : t ∈ J)
    (pr : K + 3 < σ * r) (pt : K + 3 < σ * t) :
    L r * U x * L t ∈ S := by
  obtain ⟨b,hb,sb,word⟩ := (fund x hx).pay r hr (by linarith)
  have rest := (fund 0 I.zero_mem).tail _ (J.sub_mem ht hb) (by rw [mul_sub]; linarith)
  have paid := S.mul_mem word rest
  rwa [mul_assoc, lowerShear_mul, add_sub_cancel] at paid

/-- The auxiliary alphabet uses upper shears of either sign. A lower shear
must be large enough to pay both of its neighbours. -/
def alphabet (I J : AddSubgroup ℚ) (σ p : ℚ) : Set Plate :=
  {A | (∃ t ∈ I, A = U t) ∨ ∃ t ∈ J, 2 * (σ * p) ≤ σ * t ∧ A = L t}

private theorem framed (fund : ∀ y ∈ I, Match S J σ K y) (jp : p ∈ J)
    (price : K + 3 < σ * p) (h : A ∈ Submonoid.closure (alphabet I J σ p)) :
    ∀ r ∈ J, σ * p ≤ σ * r → ∀ t ∈ J, σ * p ≤ σ * t →
      ∀ b ∈ I, L r * A * U b * L t ∈ S := by
  induction h using Submonoid.closure_induction_right with
  | one =>
    intro r hr sr t ht st b hb
    rw [mul_one]
    exact enclose fund hb hr ht (price.trans_le sr) (price.trans_le st)
  | mul_right W _ Z hz ih =>
    intro r hr sr t ht st b hb
    rcases hz with ⟨u,hu,rfl⟩ | ⟨v,hv,sv,rfl⟩
    · rw [← mul_assoc, mul_assoc _ (U u), upperShear_mul]
      exact ih r hr sr t ht st _ (I.add_mem hu hb)
    · have first := ih r hr sr p jp le_rfl 0 I.zero_mem
      rw [show U (0 : ℚ) = 1 by decide, mul_one] at first
      have last := enclose fund hb (J.sub_mem hv jp) ht
        (by rw [mul_sub]; linarith) (price.trans_le st)
      have paid := S.mul_mem first last
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (L p), lowerShear_mul, add_sub_cancel] at paid
      rw [← mul_assoc]
      exact paid

/-- Full transfer with no margin on the requested matrix. In applications
the auxiliary monoid is a group containing both signs of the padding shear. -/
theorem transfer (fund : ∀ y ∈ I, Match S J σ K y) (jp : p ∈ J)
    (price : K + 3 < σ * p)
    (paid : L (-p) * A * L (-p) ∈ Submonoid.closure (alphabet I J σ p)) : A ∈ S := by
  have result := framed fund jp price paid p jp le_rfl p jp le_rfl 0 I.zero_mem
  rwa [show U (0 : ℚ) = 1 by decide, mul_one, ← mul_assoc, ← mul_assoc,
    lowerShear_mul, add_neg_cancel, show L (0 : ℚ) = 1 by decide, one_mul,
    mul_assoc, lowerShear_mul, neg_add_cancel, show L (0 : ℚ) = 1 by decide, mul_one] at result

end MatrixMortality.ShearLock
