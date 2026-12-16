import MatrixMortality.ReturnRealize

/-!
# Choosing both scales for the reader

The circuit supplies a digit bound and Taylor remainder bounds.
The real denominator scale can be fixed before choosing the prime;
no estimate depends on a successful word length.
-/

namespace MatrixMortality.ReturnHinge

/-- All costs that must be met before the radix is chosen. -/
structure Covered (T D B : ℕ) : Prop where
  /-- First comparison. -/
  digit : D ≤ B
  /-- Original prefix. -/
  input : ledger T (initial T D) 29 ≤ B
  /-- Quotient denominator. -/
  pivot : mass (stock T D) 22 ≤ B
  /-- Short prefix. -/
  short : ledger T (mass (stock T D) 27) 11 ≤ B
  /-- Long prefix. -/
  long : ledger T (mass (stock T D) 27) 2 ≤ B

/-- Explicit uniform comparison budget. -/
def allowance (T D : ℕ) :=
  max D (max (ledger T (initial T D) 29) (max (mass (stock T D) 22)
    (max (ledger T (mass (stock T D) 27) 11) (ledger T (mass (stock T D) 27) 2))))

theorem affordable (T D : ℕ) : Covered T D (allowance T D) := by
  have bound (d i p s l : ℕ) : let b := max d (max i (max p (max s l)))
      d ≤ b ∧ i ≤ b ∧ p ≤ b ∧ s ≤ b ∧ l ≤ b := by dsimp; omega
  have hit := bound D (ledger T (initial T D) 29) (mass (stock T D) 22)
    (ledger T (mass (stock T D) 27) 11) (ledger T (mass (stock T D) 27) 2)
  exact ⟨hit.1,hit.2.1,hit.2.2.1,hit.2.2.2.1,hit.2.2.2.2⟩

variable {T D B N : ℕ} {q : ℚ} {g : Dial q} {s : Place q}

theorem Clear.lower {p b : ℕ} (a : Clear s p) (le : b ≤ p) : Clear s b :=
  fun x ne lim => a x ne (lim.trans_le le)

theorem Covered.reader (cost : Covered T D B) (f : g.Fit s) (t : Tape g s T)
    (slopes : Slopes g s T) (floor : 34 ≤ N) (size : 4 ≤ N*(1+g.v))
    (small : |q| * B ≤ 1/4) (clear : Clear s (4*(N+B+10))) : Reader g s T D N := by
  have real {C : ℕ} (le : C ≤ B) : |q| * C ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast le : (C:ℚ) ≤ B) (abs_nonneg _)).trans small
  have test {A n : ℕ} (le : ledger T A n ≤ B) : Ready g s T N A n :=
    ⟨f,t,⟨t.armed f,size,floor,clear.lower (by omega)⟩,real le⟩
  have le := cost.digit
  exact ⟨⟨f,t,slopes,clear.lower (by omega)⟩,test cost.input,test cost.short,test cost.long,
    real cost.pivot⟩

/-- Tested exponents are at most this large when the real radix is
between 1/(R+1) and 1/R in absolute value. -/
def reserve (R : ℕ) := 8*(R+1)^8+34

private theorem enough {R : ℕ} (mask : 1/2 ≤ g.mask) (lo : 1/((R:ℚ)+1) ≤ |q|) :
    4 ≤ (reserve R:ℚ)*(1+g.v) := by
  have big : 1 ≤ |q| * ((R:ℚ)+1) := (div_le_iff₀ (by positivity)).mp lo
  have pow := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1) big 8
  rw [one_pow,mul_pow,← abs_pow,abs_of_nonneg (by positivity : 0 ≤ q^8)] at pow
  have paid := mul_le_mul_of_nonneg_right pow (show 0 ≤ g.mask by linarith)
  have more := mul_nonneg (show 0 ≤ q^8 by positivity) (show 0 ≤ g.mask by linarith)
  rw [reserve,Dial.v]
  push_cast
  linarith only [mask,paid,more]

theorem Covered.radix_reader (cost : Covered T D B) {R M : ℕ} (real : 4*B+1000 ≤ R)
    (pos : 0 < M) {s : Place (radix R M)} {g : Dial (radix R M)} (f : g.Fit s)
    (t : Tape g s T) (slopes : Slopes g s T) (half : 1/2 ≤ g.mask)
    (clear : Clear s (4*(reserve R+B+10))) : Reader g s T D (reserve R) := by
  have high : 0 < R := by omega
  obtain ⟨_,lo,hi⟩ := radix_bounds high pos
  have size : (4:ℚ)*B+1000 ≤ R := by exact_mod_cast real
  refine cost.reader f t slopes (by rw [reserve]; omega) (enough half lo) ?_ clear
  refine (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg B)).trans ?_
  field_simp
  linarith

end MatrixMortality.ReturnHinge
