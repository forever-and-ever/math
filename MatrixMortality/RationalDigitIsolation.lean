import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Isolated small digits at a rational radix

At a reduced radix P/Q, a nonnegative digit string bounded by both P and Q
has no other nonnegative representation, even with unbounded competing digits.
-/

namespace MatrixMortality.RationalBlock

/-- Least-significant digit first. Trailing zero padding is immaterial. -/
def value (r : ℚ) : List ℕ → ℚ
  | [] => 0
  | d :: ds => d + r * value r ds

theorem value_append (r : ℚ) (a b : List ℕ) :
    value r (a ++ b) = value r a + r ^ a.length * value r b := by
  induction a with
  | nil => simp [value]
  | cons d ds ih => simp [value, ih, pow_succ]; ring

private theorem value_nonneg {r : ℚ} (hr : 0 ≤ r) (ds : List ℕ) : 0 ≤ value r ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hr ih)

private theorem clearValue (p q : ℕ) (hq : 0 < q) (ds : List ℕ) (k : ℕ)
    (bound : ds.length ≤ k) :
    ∃ z : ℤ, value (p / (q : ℚ)) ds * q ^ k = z := by
  induction k generalizing ds with
  | zero =>
    have empty : ds = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp bound)
    exact ⟨0, by simp [empty, value]⟩
  | succ k ih =>
    cases ds with
    | nil => exact ⟨0, by simp [value]⟩
    | cons d ds =>
      obtain ⟨z, hz⟩ := ih ds (by simpa using bound)
      refine ⟨d * (q : ℤ) ^ (k + 1) + p * z, ?_⟩
      push_cast
      rw [← hz, value, pow_succ]
      field_simp

private theorem carry_step (p q : ℕ) (hq : 0 < q)
    (coprime : IsCoprime (p : ℤ) (q : ℤ)) (a c : List ℕ) (d : ℤ)
    (balance : (d : ℚ) = (p / (q : ℚ)) * (value (p / (q : ℚ)) c - value (p / (q : ℚ)) a)) :
    (p : ℤ) ∣ d := by
  let k := a.length + c.length
  obtain ⟨za, ha⟩ := clearValue p q hq a k (by dsimp [k]; omega)
  obtain ⟨zc, hc⟩ := clearValue p q hq c k (by dsimp [k]; omega)
  have cleared : (d : ℚ) * q ^ (k + 1) = p * ((zc : ℚ) - za) := by
    rw [balance, ← ha, ← hc, pow_succ]
    field_simp
  have integral : d * (q : ℤ) ^ (k + 1) = p * (zc - za) := by exact_mod_cast cleared
  have powers : IsCoprime (p : ℤ) ((q : ℤ) ^ (k + 1)) := coprime.pow_right
  exact powers.dvd_of_dvd_mul_right ⟨_, integral⟩

private theorem read_carry (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (coprime : IsCoprime (p : ℤ) (q : ℤ)) (a c : List ℕ)
    (small : ∀ digit ∈ c, digit < p ∧ digit < q) (t : ℕ) (multiple : q ∣ t)
    (balance : t + value (p / (q : ℚ)) a = value (p / (q : ℚ)) c) :
    t = 0 ∧ ∀ i, a.getD i 0 = c.getD i 0 := by
  have rpos : 0 < (p / (q : ℚ)) := by positivity
  induction c generalizing a t with
  | nil =>
    have both : t = 0 ∧ value (p / (q : ℚ)) a = 0 := by
      have pos := value_nonneg rpos.le a
      change (t : ℚ) + value _ a = 0 at balance
      exact ⟨by exact_mod_cast (show (t : ℚ) = 0 by linarith), by linarith⟩
    refine ⟨both.1, ?_⟩
    have zero := both.2
    clear balance both
    induction a with
    | nil => simp
    | cons d ds ih =>
      have pos := value_nonneg rpos.le ds
      change (d : ℚ) + _ * value _ ds = 0 at zero
      have tail_zero : value (p / (q : ℚ)) ds = 0 := by nlinarith
      have head_zero : d = 0 := by exact_mod_cast (show (d : ℚ) = 0 by nlinarith)
      intro i
      cases i with
      | zero => simpa using head_zero
      | succ i => simpa using ih tail_zero i
  | cons d ds ih =>
    have bounds := small d (by simp)
    let b := a.headD 0
    have unwrap : value (p / (q : ℚ)) a = b + (p / (q : ℚ)) * value (p / (q : ℚ)) a.tail := by
      cases a <;> simp [b, value]
    have offset : (((t : ℤ) + b - d : ℤ) : ℚ) =
        (p / (q : ℚ)) * (value (p / (q : ℚ)) ds - value (p / (q : ℚ)) a.tail) := by
      push_cast
      rw [unwrap, value] at balance
      linarith
    obtain ⟨z, hz⟩ := carry_step p q hq coprime a.tail ds _ offset
    have zn : 0 ≤ z := by
      by_contra! neg
      have one_le : z ≤ -1 := by omega
      have bound := mul_le_mul_of_nonneg_left one_le (Int.natCast_nonneg p)
      omega
    lift z to ℕ using zn
    have recurse : (q * z : ℕ) + value (p / (q : ℚ)) a.tail = value (p / (q : ℚ)) ds := by
      rw [hz] at offset
      push_cast at offset ⊢
      field_simp at offset
      nlinarith
    obtain ⟨empty, digits⟩ := ih a.tail (fun i hi => small i (by simp [hi]))
      (q * z) (dvd_mul_right _ _) recurse
    have zzero : z = 0 := (Nat.mul_eq_zero.mp empty).resolve_left hq.ne'
    simp [zzero] at hz
    have tzero : t = 0 := by
      by_contra! ne
      have lower := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) multiple
      omega
    refine ⟨tzero, fun i => ?_⟩
    cases i with
    | zero =>
      have beq : b = d := by omega
      cases a <;> simpa [b] using beq
    | succ i => cases a <;> simpa using digits i

/-- Equality to protected digits forces equality at every position, including padding. -/
theorem isolated {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (coprime : Nat.Coprime p q)
    {a c : List ℕ} (small : ∀ digit ∈ c, digit < p ∧ digit < q)
    (equal : value (p / (q : ℚ)) a = value (p / (q : ℚ)) c) :
    ∀ i, a.getD i 0 = c.getD i 0 :=
  (read_carry p q hp hq coprime.isCoprime a c small 0 (dvd_zero _) (by simpa using equal)).2

end MatrixMortality.RationalBlock
