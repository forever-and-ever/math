import MatrixMortality.DigitReset
import MatrixMortality.PositiveBasis

/-!
# Putting the expansion and the digits back into the original alphabet

The normalized second word divides by r. Sliding a copy of the
first word through it changes the numerator by a geometric sum.
Pairs of slides and squares of expansions absorb both signs.
-/

namespace MatrixMortality.DigitWindow

open PositiveBasis Ferrers

local notation "Map" => Equiv.Perm ℚ

/-- The offset of the s-th slide. -/
def offset (n : ℤ) : ℕ → ℤ
  | 0 => 0
  | s+1 => 1+n*offset n s

/-- Use two slides as one digit, so the base is positive. -/
def pairs (n r : ℤ) (e : ℕ) (d : ℤ) : Prop :=
  ∃ s ≤ e, ∃ f ≤ e, d = offset n s+r*offset n f

/-- A normalized fan of words with expansion T and contraction C T^e. -/
structure Fan (X Y T C : Map) (i j k l e : ℕ) (n r : ℤ) (t : ℚ) : Prop where
  first : Spell X Y i k T
  slides : ∀ s ≤ e, Spell X Y j l (T^s*C*T^(e-s))
  expand : ∀ z : ℚ, T z = n*z+t
  unit : (r-1:ℚ)*t = 1
  shrink : ∀ z : ℚ, (C*T^e : Map) z = z/r

/-- At a signed binary slope the first two slides alone suffice.
In two steps the four digits are consecutive in either orientation. -/
theorem binary (n r : ℤ) {e : ℕ} (pos : 0 < e) (sign : r = 2 ∨ r = -2) :
    ∃ l h, l < h ∧ Solid 4 (pairs n r e) l h 0 := by
  have step : ∀ i : ℕ, i < 4 →
      (i:ℤ) = 0 ∨ (i:ℤ) = 1 ∨ (i:ℤ) = 2 ∨ (i:ℤ) = 3 := by omega
  have a : pairs n r e 0 := ⟨0, by omega, 0, by omega, by simp [offset]⟩
  have b : pairs n r e 1 := ⟨1, by omega, 0, by omega, by simp [offset]⟩
  have c : pairs n r e r := ⟨0, by omega, 1, by omega, by simp [offset]⟩
  have d : pairs n r e (1+r) := ⟨1, by omega, 1, by omega, by simp [offset]⟩
  rcases sign with rfl | rfl
  · refine ⟨_, _, ?_, consecutive (by decide) 0 (by decide) (by decide) ?_⟩
    · norm_num
    intro i hi
    rcases step i hi with eq | eq | eq | eq
    · rw [eq, sub_zero]; exact a
    · rw [eq, sub_zero]; exact b
    · rw [eq, sub_zero]; exact c
    · rw [eq, sub_zero]; exact d
  · refine ⟨_, _, ?_, consecutive (by decide) 2 (by decide) (by decide) ?_⟩
    · norm_num
    intro i hi
    rcases step i hi with eq | eq | eq | eq
    · rw [eq]; exact c
    · rw [eq]; exact d
    · rw [eq]; exact a
    · rw [eq]; exact b

variable {X Y T C : Map} {i j k l e m N : ℕ} {n r : ℤ} {p x y t low high : ℚ}

local notation "U" => (n.natAbs^2 : ℕ)
local notation "V" => (r.natAbs^2 : ℕ)

private theorem square (n : ℤ) : (↑(n.natAbs^2:ℕ):ℚ) = (n:ℚ)^2 := by
  rw [← Int.cast_natCast, Int.natCast_pow, Int.natCast_natAbs]
  push_cast
  exact sq_abs _

private theorem slide (f : Fan X Y T C i j k l e n r t) (nr : r ≠ 0) (s : ℕ) (small : s ≤ e)
    (z : ℚ) : (T^s*C*T^(e-s) : Map) z = (z+offset n s)/r := by
  induction s generalizing z with
  | zero => simpa [offset] using f.shrink z
  | succ s ih =>
    obtain ⟨w,rfl⟩ := T.surjective z
    have step : T^(s+1)*C*T^(e-(s+1))*T = T*(T^s*C*T^(e-s)) := by
      rw [mul_assoc, ← pow_succ, show e-(s+1)+1 = e-s by omega, pow_succ' T s]
      simp only [mul_assoc]
    rw [← Equiv.Perm.mul_apply, step, Equiv.Perm.mul_apply, ih (by omega), f.expand, f.expand,
      offset]
    have pos : (r:ℚ) ≠ 0 := by exact_mod_cast nr
    push_cast
    field_simp
    linear_combination f.unit

private theorem digit (f : Fan X Y T C i j k l e n r t) (nr : r ≠ 0)
    {d : ℤ} (hd : pairs n r e d) :
    ∃ W, Spell X Y (2*j) (2*l) W ∧ ∀ z : ℚ, W z = (z+d)/V := by
  obtain ⟨s, hs, a, ha, rfl⟩ := hd
  refine ⟨_, by simpa only [two_mul] using (f.slides _ ha).mul (f.slides _ hs), fun z => ?_⟩
  rw [Equiv.Perm.mul_apply, slide f nr _ hs, slide f nr _ ha, square]
  have pos : (r:ℚ) ≠ 0 := by exact_mod_cast nr
  push_cast
  field_simp
  ring

private theorem trace (f : Fan X Y T C i j k l e n r t) (nr : r ≠ 0)
    {h : ℕ} (w : Write V (pairs n r e) x h y) :
    ∃ W, Spell X Y (h*(2*j)) (h*(2*l)) W ∧ W x = y := by
  induction w with
  | empty => exact ⟨1, by simpa using (Spell.empty : Spell X Y 0 0 1), rfl⟩
  | @put a z d _ hd ih =>
    obtain ⟨A, hA, eq⟩ := ih
    obtain ⟨B, hB, act⟩ := digit f nr hd
    rw [Nat.succ_mul a, Nat.succ_mul a, add_comm (a*(2*j)), add_comm (a*(2*l))]
    exact ⟨_, hB.mul hA, by rw [Equiv.Perm.mul_apply, eq, act]⟩

private theorem fly (f : Fan X Y T C i j k l e n r t) (fixed : T p = p)
    (x : ℚ) (a : ℕ) : (T^(a*2) : Map) x = rise U p x a := by
  have eq : ∀ z : ℚ, T z = p+n*(z-p) := by
    intro z
    rw [f.expand]
    have center := (f.expand p).symm.trans fixed
    linarith only [center]
  unfold rise
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, add_comm, pow_add, Equiv.Perm.mul_apply, pow_two T, Equiv.Perm.mul_apply,
      ih, eq, eq, square, pow_succ _ a]
    ring

/-- A forward word in X and Y joins aligned endpoints in the two large
regions with both occurrence counts given explicitly. -/
theorem fire (f : Fan X Y T C i j k l e n r t) (fixed : T p = p)
    (big : 1 < U) (wide : 1 < V) (apart : Apart U V)
    (solid : Solid V (pairs n r e) low high N) (room : low < high)
    (side : p < x ∧ high < y ∨ x < p ∧ y < low)
    (start : ℕ) (step : 0 < m)
    (align : ∀ a b : ℕ, start ≤ a → start ≤ b →
      ∃ z : ℤ, (V:ℚ)^(m*b)*y-rise U p x (m*a) = z) :
    ∃ a b : ℕ, start ≤ a ∧ start ≤ b ∧ ∃ W, W x = y ∧
      Spell X Y (m*b*(2*j)+m*a*2*i) (m*b*(2*l)+m*a*2*k) W := by
  obtain ⟨a, b, ca, cb, path⟩ := land big wide apart solid room side 0 0 start step
    (by simpa using align)
  simp only [Nat.add_zero] at path
  have nr : r ≠ 0 := by intro eq; simp [eq] at wide
  obtain ⟨W, hw, act⟩ := trace f nr path
  exact ⟨a, b, ca, cb, W * T^(m*a*2), by rw [Equiv.Perm.mul_apply, fly f fixed, act],
    hw.mul (f.first.pow _)⟩

end MatrixMortality.DigitWindow
