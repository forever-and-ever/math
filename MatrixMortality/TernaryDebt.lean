import MatrixMortality.DigitBand
import MatrixMortality.DigitDebt

/-!
# Paying ternary carries with a bounded reserve

A vertex is the current height plus the reserve D. Heights always
stay in this finite range. Only the low reading must preserve its
allowed carry classes: the final difference paths use just vertices
zero and one, then climb back to D.
-/

namespace MatrixMortality.TernaryDebt

open DigitBand DigitDebt DigitWindow

/-- Six consecutive high levels allow the clipping move. -/
abbrev Level (D : ℕ) := Fin (D + 6)

/-- Scaled offset of the digit at shifted height h. -/
def digit (n : ℤ) (D : ℕ) (h : Level D) : ℤ := offset n h.val - offset n D

variable {n r t : ℤ} {D e k : ℕ} {i j : Level D}

private def edge (n : ℤ) (D e : ℕ) (i j : Level D) (a : ℤ) : Prop :=
  j.val ≤ i.val + e ∧ a = digit n D j

private theorem trit (base : r = 3 ∨ r = -3) (ne : t ≠ 0) :
    ∃ d m : ℤ, -1 ≤ d ∧ d ≤ 1 ∧ m.natAbs < t.natAbs ∧ t = d+r*m := by
  let d := (t+1)%3 - 1
  have left : -1 ≤ d := by unfold d; omega
  have right : d ≤ 1 := by unfold d; omega
  rcases base with pos | neg
  · refine ⟨d, (t+1)/3, left, right, by omega, ?_⟩
    rw [pos]; unfold d; omega
  · refine ⟨d, -((t+1)/3), left, right, by omega, ?_⟩
    rw [neg]; unfold d; omega

private theorem unit_gap {u : ℕ} (budget : 1 ≤ u) (d : ℤ) (lo : -1 ≤ d) (hi : d ≤ 1)
    (i j : Level D) (n : ℤ) :
    ∃ x y a, edge n D u i x a ∧ edge n D u j y (a+d) := by
  let x : Level D := ⟨0, by omega⟩
  let y : Level D := ⟨1, by omega⟩
  have rise : digit n D y = digit n D x + 1 := by
    simp only [digit, x, y, offset]
    ring
  have down (h : Level D) : edge n D u h x (digit n D x) := ⟨Nat.zero_le _, rfl⟩
  have up (h : Level D) : edge n D u h y (digit n D y) := ⟨by change 1 ≤ _; omega, rfl⟩
  rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with neg | zero | pos
  · exact ⟨y, x, _, up i, (show digit n D y + d = digit n D x by omega).symm ▸ down j⟩
  · exact ⟨x, x, _, down i, by simpa [zero] using down j⟩
  · exact ⟨x, y, _, down i, (show digit n D x + d = digit n D y by omega).symm ▸ up j⟩

private theorem pair {u : ℕ} (budget : 1 ≤ u) (n : ℤ) (base : r = 3 ∨ r = -3)
    (i j : Level D) (t : ℤ) :
    ∃ k l a, Run r (edge n D u) i l k a ∧ Run r (edge n D u) j l k (a+t) := by
  generalize h : t.natAbs = m
  induction m using Nat.strong_induction_on generalizing i j t with
  | h m ih =>
    by_cases zero : t = 0
    · let x : Level D := ⟨0, by omega⟩
      have drop (s : Level D) : Run r (edge n D u) s x 1 (digit n D x) := by
        have e : edge n D u s x (digit n D x) := ⟨Nat.zero_le _, rfl⟩
        simpa using Run.step (v := r) e (Run.empty x)
      exact ⟨_, _, _, drop i, by simpa [zero] using drop j⟩
    obtain ⟨d, u, lo, hi, short, eq⟩ := trit base zero
    obtain ⟨x, y, a, left, right⟩ := unit_gap budget d lo hi i j n
    obtain ⟨k, l, b, p, q⟩ := ih _ (short.trans_eq h) x y u rfl
    refine ⟨_, _, _, .step left p, ?_⟩
    rw [eq, show a+r*b+(d+r*u) = a+d+r*(b+u) by ring]
    exact .step right q

private theorem climb {u : ℕ} (budget : 1 ≤ u) (n r : ℤ) (i : Level D) (k : ℕ) (small : k ≤ D) :
    ∃ a, Run r (edge n D u) i ⟨k, by omega⟩ (k+1) a := by
  induction k with
  | zero => exact ⟨_, .step ⟨Nat.zero_le _, rfl⟩ (.empty _)⟩
  | succ k ih =>
    obtain ⟨a,p⟩ := ih (by omega)
    let x : Level D := ⟨k+1, by omega⟩
    have last : edge n D u ⟨k, by omega⟩ x (digit n D x) := ⟨by change k+1 ≤ k+u; omega, rfl⟩
    exact ⟨_, p.append (.step last (.empty _))⟩

/-- Clear the geometric sum without division. -/
theorem geometric (n : ℤ) (m : ℕ) : (n-1)*offset n m = n^m-1 := by
  induction m with
  | zero => simp [offset]
  | succ m ih =>
    rw [offset, pow_succ]
    linear_combination n * ih

/-- Changing the zero of height subtracts a baseline and rescales each digit. -/
theorem digitValue (nz : (n:ℚ) ≠ 0) (one : (n:ℚ) ≠ 1) (j D : ℕ) :
    (((offset n j - offset n D:ℤ):ℚ)/(n:ℚ)^D) = gap n ((j:ℤ)-D) := by
  have eq (s : ℕ) : ((n:ℚ)-1) * (offset n s : ℚ) = (n:ℚ)^s-1 := by
    exact_mod_cast geometric n s
  rw [gap,zpow_sub₀ nz,zpow_natCast,zpow_natCast,Int.cast_sub]
  field_simp [sub_ne_zero.mpr one]
  linear_combination eq j - eq D

private theorem path {u : ℕ} (nz : (n:ℚ) ≠ 0) (one : (n:ℚ) ≠ 1) (budget : u ≤ e)
    (walk : Run r (edge n D u) i j k t) (paid : D ≤ j.val) :
    Path n r e ((i.val:ℤ)-D) k ((t:ℚ)/n^D) := by
  induction walk with
  | empty i =>
    rw [Int.cast_zero, zero_div]
    exact .stop (by omega)
  | @step i j l m a b step _ ih =>
    obtain ⟨rise, rfl⟩ := step
    rw [Int.cast_add, Int.cast_mul, add_div, digit, digitValue nz one, mul_div_assoc]
    exact .pay (by omega) (ih paid)

/-- Read any difference at scale n⁻ᴰ. Both paths climb back to a
nonnegative height, even when one starts at the bottom. -/
theorem difference (nz : (n:ℚ) ≠ 0) (one : (n:ℚ) ≠ 1) (base : r = 3 ∨ r = -3)
    (budget : 1 ≤ e) (D : ℕ) (z : ℤ) :
    ∃ (k : ℕ) (a : ℤ), Path n r e 0 k ((a:ℚ)/n^D) ∧
      Path n r e (-(D:ℤ)) k (((a+z:ℤ):ℚ)/n^D) := by
  obtain ⟨k,l,a,p,q⟩ := pair budget n base (D := D) ⟨D, by omega⟩ ⟨0, by omega⟩ z
  obtain ⟨b,tail⟩ := climb budget n r l D le_rfl
  refine ⟨k+(D+1), a+r^k*b, ?_, ?_⟩
  · simpa using path nz one le_rfl (p.append tail) le_rfl
  · rw [show a+r^k*b+z = a+z+r^k*b by ring]
    simpa using path nz one le_rfl (q.append tail) le_rfl

/-- A residue-stable carry rule gives actual settled paths on an
interval of radius 3^m with a single constant number of extra steps. -/
theorem band (nz : (n:ℚ) ≠ 0) (one : (n:ℚ) ≠ 1) (base : r = 3 ∨ r = -3)
    (budget : 2 ≤ e) {L : ℕ} (ok : Level D → ℤ → Prop)
    (stable : ∀ i t u, ok i t → ok i (t+r^L*u))
    (read : ∀ i t, ok i t → ∃ j w, j.val ≤ i.val + 2 ∧
      t = digit n D j + r*w ∧ ok j w) :
    ∃ k c, ∀ (m : ℕ) (t : ℤ), ok ⟨D, by omega⟩ t → |t| ≤ |r|^m →
      Path n r e 0 (m+k) (((t+r^m*c:ℤ):ℚ)/n^D) := by
  let B := ∑ h : Level D, |digit n D h|
  have cover : Cover r B (edge n D 2) ok := by
    refine ⟨by rcases base with h | h <;> rw [h] <;> decide, Finset.sum_nonneg
      (fun _ _ => abs_nonneg _), ?_, pair (by decide) n base⟩
    intro i t good
    obtain ⟨j,w,small,eq,last⟩ := read i t good
    exact ⟨j, _, w, ⟨small, rfl⟩, Finset.single_le_sum (f := fun h => |digit n D h|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j), eq, last⟩
  obtain ⟨k,c,l,batch⟩ := slice cover ⟨D, by omega⟩ stable
  obtain ⟨a,tail⟩ := climb (u := 2) (by decide) n r l D le_rfl
  refine ⟨k+(D+1), c+r^k*a, fun m t good ht => ?_⟩
  have full := (batch m _ t good ht).append tail
  have decode := path nz one budget full le_rfl
  rw [show t+r^m*(c+r^k*a) = t+r^m*c+r^(m+k)*a by ring]
  simpa [Nat.add_assoc] using decode

end MatrixMortality.TernaryDebt
