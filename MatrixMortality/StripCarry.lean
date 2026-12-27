import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Local cancellation on a rational line of scales

A zero sum in a rational radix larger than one can be cleared by
neighboring pairs. Each nonzero transfer is close to a nonzero digit,
even on a string padded with arbitrarily many zeros.
-/

namespace MatrixMortality.StripCarry

variable {p q c d m j : ℤ} {w : List ℤ}

/-- Signed digits in order of increasing exponent. -/
def value (r : ℚ) : List ℤ → ℚ
  | [] => 0
  | a :: t => a+r*value r t

/-- Number of consecutive zeros up through the current digit. -/
def age (j a : ℤ) : ℤ := if a = 0 then j+1 else 0

/-- Incoming carry c represents an addition of q*c at this site.
A transfer can be placed only within m steps of a nonzero digit. -/
inductive Clear (p q m : ℤ) : ℤ → ℤ → List ℤ → Prop
  | done (j : ℤ) : Clear p q m 0 j []
  | step {a c d j : ℤ} {t : List ℤ}
      (pay : a+q*c = p*d) (bound : |d| ≤ m) (near : d ≠ 0 → age j a < m)
      (tail : Clear p q m d (age j a) t) : Clear p q m c j (a :: t)

private theorem denominator (p q : ℤ) (hq : 0 < q) (w : List ℤ) :
    ∃ t : ℤ, value (p/(q : ℚ)) w * q^w.length = t := by
  have nz : (q : ℚ) ≠ 0 := by positivity
  induction w with
  | nil => exact ⟨0,by simp [value]⟩
  | cons a w ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨a*q^(w.length+1)+p*t,?_⟩
    push_cast
    rw [← ht, value, List.length_cons, pow_succ]
    field_simp

private theorem pay {a : ℤ} (hq : 0 < q) (co : IsCoprime p q)
    (zero : (q : ℚ)*c+value (p/(q : ℚ)) (a :: w) = 0) : p ∣ a+q*c := by
  obtain ⟨t,ht⟩ := denominator p q hq w
  have nz : (q : ℚ) ≠ 0 := by positivity
  have eq : ((a : ℚ)+q*c)*q^(w.length+1) = p*(-t : ℚ) := by
    rw [value] at zero
    rw [← ht, pow_succ]
    field_simp at zero
    linear_combination (q : ℚ)^w.length * zero
  exact co.pow_right.dvd_of_dvd_mul_right ⟨-t,by exact_mod_cast eq⟩

private theorem budget {a : ℤ} (hq : 0 < q) (hp : q < p) (ha : |a| ≤ m)
    (hc : |c| ≤ m) (hj : c ≠ 0 → |c|+j ≤ m) (h : a+q*c = p*d) :
    |d| ≤ m ∧ (d ≠ 0 → |d|+age j a ≤ m) := by
  have hh : p*|d| = |a+q*c| := by
    rw [h,abs_mul,abs_of_pos (hq.trans hp)]
  have hm := (abs_nonneg a).trans ha
  have cap : |d| ≤ m := by
    refine le_of_mul_le_mul_left ?_ (hq.trans hp)
    calc
      p*|d| = |a+q*c| := hh
      _ ≤ |a|+q*|c| := by simpa [abs_mul,abs_of_pos hq] using abs_add_le a (q*c)
      _ ≤ m+q*m := add_le_add ha (mul_le_mul_of_nonneg_left hc hq.le)
      _ ≤ p*m := by nlinarith [mul_le_mul_of_nonneg_right (show q+1 ≤ p by omega) hm]
  refine ⟨cap,fun hd => ?_⟩
  by_cases z : a = 0
  · have hd' : 0 < |d| := abs_pos.mpr hd
    have down : |d| < |c| := by
      refine lt_of_mul_lt_mul_left ?_ hq.le
      rw [z,zero_add,abs_mul,abs_of_pos hq] at hh
      exact (mul_lt_mul_of_pos_right hp hd').trans_eq hh
    have live := hj (abs_pos.mp (hd'.trans down))
    simp only [age,z,↓reduceIte]
    omega
  · simpa [age,z] using cap

private theorem cancel (hq : 0 < q) (hp : q < p) (co : IsCoprime p q)
    (small : ∀ a ∈ w, |a| ≤ m) (hc : |c| ≤ m) (hj : c ≠ 0 → |c|+j ≤ m)
    (zero : (q : ℚ)*c+value (p/(q : ℚ)) w = 0) :
    Clear p q m c j w := by
  have nq : (q : ℚ) ≠ 0 := by positivity
  have np : (p : ℚ) ≠ 0 := by exact_mod_cast (hq.trans hp).ne'
  induction w generalizing c j with
  | nil =>
    have empty : c = 0 := by simpa [value,nq] using zero
    exact empty.symm ▸ Clear.done j
  | cons a w ih =>
    obtain ⟨d,h⟩ := pay hq co zero
    obtain ⟨cap,locality⟩ := budget hq hp (small a List.mem_cons_self) hc hj h
    refine .step h cap (fun hd => ?_) (ih (fun i hi => small i (List.mem_cons_of_mem _ hi))
      cap locality ?_)
    · exact lt_of_lt_of_le (lt_add_of_pos_left _ (abs_pos.mpr hd)) (locality hd)
    · have lift : (a : ℚ)+q*c = p*d := by exact_mod_cast h
      rw [value] at zero
      field_simp at zero
      refine mul_left_cancel₀ np ?_
      linear_combination zero - (q : ℚ)*lift

private theorem Clear.sound (h : Clear p q m c j w) (hq : 0 < q) :
    (q : ℚ)*c+value (p/(q : ℚ)) w = 0 := by
  have nz : (q : ℚ) ≠ 0 := by positivity
  induction h with
  | done => simp [value]
  | @step a c d j t pay _ _ _ ih =>
    have eq : (a : ℚ)+q*c = p*d := by exact_mod_cast pay
    rw [value]
    field_simp
    linear_combination (q : ℚ)*eq + (p : ℚ)*ih

/-- No transfer can cross a run of m zeros. The starting age m
also excludes a transfer before the first nonzero digit. -/
theorem local_iff (hq : 0 < q) (hp : q < p) (co : IsCoprime p q) (hm : 0 ≤ m)
    (small : ∀ a ∈ w, |a| ≤ m) :
    value (p/(q : ℚ)) w = 0 ↔ Clear p q m 0 m w := by
  constructor
  · intro h
    exact cancel hq hp co small (by simpa using hm) (by simp) (by simpa using h)
  · intro h
    simpa using h.sound hq

end MatrixMortality.StripCarry
