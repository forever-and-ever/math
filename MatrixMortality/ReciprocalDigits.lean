import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low digits with a bounded signed alphabet

A trace specifies only a prefix, starting at the units place. No upper
bound on the unexamined part of the integer is needed.
-/

namespace MatrixMortality.Reciprocal

/-- Signed digits in order of increasing place value. -/
abbrev Tape := ℕ → ℤ

/-- Value of the first i digits, without normalization. -/
def read (B : ℤ) (f : Tape) : ℕ → ℤ
  | 0 => 0
  | i+1 => read B f i + B^i * f i

/-- All requested low truncations agree modulo the next place value. -/
def Trace (B : ℤ) (l : ℕ) (x : ℤ) (f : Tape) :=
  ∀ i ≤ l, x ≡ read B f i [ZMOD B^i]

/-- Multiply by a power of the base, filling with zeros on the left. -/
def delay (r : ℕ) (f : Tape) : Tape := fun i => if r ≤ i then f (i-r) else 0

/-- Unit impulse at the first digit. -/
def head : Tape := fun i => if i = 0 then 1 else 0

variable {B x y : ℤ} {l : ℕ} {f g : Tape}

theorem Trace.shorten (h : Trace B l x f) {j : ℕ} (le : j ≤ l) : Trace B j x f :=
  fun _ lt => h _ (lt.trans le)

theorem Trace.of_modEq (h : x ≡ read B f l [ZMOD B^l]) : Trace B l x f := by
  induction l with
  | zero => exact fun i le => by simpa [Nat.eq_zero_of_le_zero le] using h
  | succ l ih =>
    have less : read B f (l+1) ≡ read B f l [ZMOD B^l] := by
      rw [Int.modEq_iff_dvd, read]
      exact ⟨-f l, by ring⟩
    intro i le
    rcases le.eq_or_lt with eq | lt
    · exact eq.symm ▸ h
    · exact ih ((h.of_dvd (pow_dvd_pow B (Nat.le_succ l))).trans less) i
        (Nat.le_of_lt_succ lt)

theorem Trace.head (B : ℤ) (l : ℕ) : Trace B l 1 Reciprocal.head := by
  intro i le
  clear le
  cases i with
  | zero => simp [Int.modEq_iff_dvd]
  | succ j =>
    have eq : read B Reciprocal.head (j+1) = 1 := by
      induction j with
      | zero => simp [read, Reciprocal.head]
      | succ j ih =>
        rw [read, ih]
        simp [Reciprocal.head]
    rw [eq]

private theorem read_delay (B : ℤ) (f : Tape) (r i : ℕ) :
    read B (delay r f) i = B^r * read B f (i-r) := by
  induction i with
  | zero => simp [read]
  | succ i ih =>
    rw [read, ih, delay]
    split
    next le =>
      rw [show i+1-r = i-r+1 by omega, read, mul_add, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le le]
    next lt => simp [show i-r = 0 by omega, show i+1-r = 0 by omega, read]

theorem Trace.delay (h : Trace B l x f) (r : ℕ) :
    Trace B l (B^r*x) (Reciprocal.delay r f) := by
  intro i le
  rw [read_delay, Int.modEq_iff_dvd, ← mul_sub]
  have div := Int.modEq_iff_dvd.mp (h (i-r) (by omega))
  refine dvd_trans (pow_dvd_pow B (show i ≤ r+(i-r) by omega)) ?_
  rw [pow_add]
  exact mul_dvd_mul_left _ div

theorem Trace.add (a : Trace B l x f) (b : Trace B l y g) : Trace B l (x+y) (f+g) := by
  intro i le
  have eq : read B (f+g) i = read B f i + read B g i := by
    clear le
    induction i with
    | zero => simp [read]
    | succ i ih =>
      rw [read, ih, read, read, Pi.add_apply]
      ring
  rw [eq]
  exact (a i le).add (b i le)

theorem Trace.scale (a : Trace B l x f) (c : ℤ) : Trace B l (c*x) (c • f) := by
  intro i le
  have eq : read B (c • f) i = c * read B f i := by
    clear le
    induction i with
    | zero => simp [read]
    | succ i ih =>
      rw [read, ih, read, Pi.smul_apply, smul_eq_mul]
      ring
  rw [eq]
  exact (a i le).mul_left c

theorem Trace.sub (a : Trace B l x f) (b : Trace B l y g) : Trace B l (x-y) (f-g) := by
  have neg : (-1 : ℤ) • g = -g := funext fun _ => by simp
  simpa only [sub_eq_add_neg, neg_one_mul, neg] using a.add (b.scale (-1))

theorem Trace.first (a : Trace B l x f) (pos : 0 < l) : x ≡ f 0 [ZMOD B] := by
  simpa [read] using a 1 pos

theorem Trace.clear (a : Trace B l x f) (nz : B ≠ 0) (div : B^l ∣ x)
    (small : ∀ i < l, |f i| < B) : ∀ i < l, f i = 0 := by
  have zero (i : ℕ) (le : i ≤ l) : B^i ∣ read B f i := by
    simpa using dvd_add (Int.modEq_iff_dvd.mp (a i le)) ((pow_dvd_pow B le).trans div)
  have step (i : ℕ) (lt : i < l) (empty : read B f i = 0) : f i = 0 := by
    have h := zero (i+1) lt
    rw [read, empty, zero_add, pow_succ] at h
    have d := (mul_dvd_mul_iff_left (pow_ne_zero i nz)).mp h
    have bound := abs_lt.mp (small i lt)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
  intro i lt
  refine step i lt ?_
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq := ih (by omega)
    rw [read, eq, step i (by omega) eq, mul_zero, zero_add]

theorem Trace.dvd (a : Trace B l x f) (empty : ∀ i < l, f i = 0) : B^l ∣ x := by
  have eq : read B f l = 0 := by
    clear a
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [read, ih (fun i lt => empty i (by omega)), empty l (by omega), mul_zero, zero_add]
  simpa [eq] using Int.modEq_iff_dvd.mp (a l le_rfl).symm

end MatrixMortality.Reciprocal
