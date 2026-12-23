import MatrixMortality.PowerRatios

/-!
# Landing in a block of digits

An expanding affine step comes first. The two counts may be in
prescribed progressions. The progressions take care of integrality;
the real scale puts the required integer in the digit interval.
-/

namespace MatrixMortality.DigitWindow

open Ferrers

/-- Append a digit to the path, acting on its current endpoint. -/
inductive Write (v : ℕ) (D : ℤ → Prop) (x : ℚ) : ℕ → ℚ → Prop
  | empty : Write v D x 0 x
  | put {n : ℕ} {y : ℚ} {d : ℤ} :
      Write v D x n y → D d → Write v D x (n+1) ((y+d)/v)

/-- Every integer strictly between the two scaled bounds can be written. -/
def Solid (v : ℕ) (D : ℤ → Prop) (l h : ℚ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ x y : ℚ, ∀ a : ℤ, (v:ℚ)^n*y-x = a →
    v^n*l < a → (a:ℚ) < v^n*h → Write v D x n y

/-- The i-th iterate of expansion by u about p. -/
def rise (u : ℕ) (p x : ℚ) (i : ℕ) : ℚ := p+u^i*(x-p)

variable {u v m N : ℕ} {D : ℤ → Prop} {p x y l h : ℚ}

/-- Place one digit before the path. -/
theorem Write.before {n : ℕ} {a : ℤ} (ha : D a)
    (w : Write v D ((x+a)/v) n y) : Write v D x (n+1) y := by
  induction w with
  | empty => exact Write.empty.put ha
  | put _ hd ih => exact ih.put hd

private def ones (v n : ℕ) : ℤ := ∑ i ∈ Finset.range n, (v:ℤ)^i

private theorem split (v n : ℕ) : ones v (n+1) = v*ones v n+1 := geom_sum_succ

private theorem spell (vp : 0 < v) (c : ℤ)
    (available : ∀ i : ℕ, i < v → D (i-c)) (n k : ℕ) (small : k < v^n)
    (address : (v:ℚ)^n*y-x+c*ones v n = k) : Write v D x n y := by
  induction n generalizing k x with
  | zero =>
    have zero : k = 0 := by simpa using small
    have eq : y = x := by simpa [zero, ones, sub_eq_zero] using address
    exact eq.symm ▸ Write.empty
  | succ n ih =>
    have lo : k/v < v^n := (Nat.div_lt_iff_lt_mul vp).mpr (by rwa [← pow_succ])
    refine Write.before (available _ (Nat.mod_lt k vp)) (ih _ lo ?_)
    have parts : (↑(k%v):ℚ)+v*↑(k/v) = k := by exact_mod_cast Nat.mod_add_div k v
    rw [split, pow_succ] at address
    push_cast at address
    rw [Int.cast_sub, Int.cast_natCast]
    apply mul_left_cancel₀ (show (v:ℚ) ≠ 0 by positivity)
    rw [mul_add, mul_sub, mul_div_cancel₀ _ (by positivity)]
    linarith only [parts, address]

private theorem scale (wide : 1 < v) (n : ℕ) (c : ℤ) :
    (c:ℚ)*ones v n = c/(v-1:ℚ)*((v:ℚ)^n-1) := by
  have id : ((v:ℚ)-1)*ones v n = (v:ℚ)^n-1 := by
    induction n with
    | zero => simp [ones]
    | succ n ih =>
      rw [split, pow_succ]
      push_cast
      linear_combination v*ih
  have big : 1 < (v:ℚ) := by exact_mod_cast wide
  rw [← id, ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr big.ne')]

/-- A complete run of digits containing zero supplies a solid interval.
The result includes nonpositive and mixed-sign digit sets. -/
theorem consecutive (wide : 1 < v) (c : ℤ) (low : 0 ≤ c) (high : c < v)
    (available : ∀ i : ℕ, i < v → D (i-c)) :
    Solid v D (-(c/(v-1:ℚ))) (1-c/(v-1:ℚ)) 0 := by
  intro n _ x y a eq left right
  have big : 1 < (v:ℚ) := by exact_mod_cast wide
  have lp : 0 ≤ (c:ℚ)/(v-1) := div_nonneg (by exact_mod_cast low) (by linarith)
  have hp : (c:ℚ)/(v-1) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0:ℚ) < v-1), one_mul]
    exact_mod_cast (show c ≤ (v:ℤ)-1 by omega)
  let k := a+c*ones v n
  have sum : (k:ℚ) = a+((v:ℚ)^n-1)*(c/(v-1:ℚ)) := by
    unfold k
    push_cast
    rw [scale wide, mul_comm ((v:ℚ)^n-1)]
  have lo : -1 < k := by
    exact_mod_cast (show (-1:ℚ) < k by linarith only [sum, left, hp])
  have hi : k < (v:ℤ)^n := by
    exact_mod_cast (show (k:ℚ) < (v:ℚ)^n by linarith only [sum, right, lp])
  have fits : k.toNat < v^n := by
    have bound : k < (↑(v^n:ℕ):ℤ) := by exact_mod_cast hi
    omega
  refine spell (by omega) c available n k.toNat fits ?_
  rw [eq, ← Int.cast_natCast k.toNat, Int.toNat_of_nonneg (by omega : 0 ≤ k)]
  simp [k]

private theorem margin (room : l < h)
    (side : p < x ∧ h < y ∨ x < p ∧ y < l) :
    ∃ a b : ℚ, 0 < a ∧ a < b ∧ ∀ t, a < t → t < b →
      l+(h-l)/4 < y-t*(x-p) ∧ y-t*(x-p) < h-(h-l)/4 := by
  rcases side with ⟨xp, yh⟩ | ⟨xp, yl⟩
  · have pos := sub_pos.mpr xp
    refine ⟨(y-h+(h-l)/4)/(x-p), (y-l-(h-l)/4)/(x-p), div_pos (by linarith) pos,
      div_lt_div_of_pos_right (by linarith) pos, ?_⟩
    intro t left right
    have lo := (div_lt_iff₀ pos).mp left
    have hi := (lt_div_iff₀ pos).mp right
    constructor <;> linarith only [lo, hi]
  · have pos := sub_pos.mpr xp
    refine ⟨(l-y+(h-l)/4)/(p-x), (h-y-(h-l)/4)/(p-x), div_pos (by linarith) pos,
      div_lt_div_of_pos_right (by linarith) pos, ?_⟩
    intro t left right
    have lo := (div_lt_iff₀ pos).mp left
    have hi := (lt_div_iff₀ pos).mp right
    constructor <;> linarith only [lo, hi]

private theorem buffer (vbig : 1 < v) (p : ℚ) (room : l < h) :
    ∃ k : ℕ, ∀ j ≥ k, |p| < (v:ℚ)^j*((h-l)/4) := by
  have pos : 0 < (h-l)/4 := by linarith
  obtain ⟨k, high⟩ := exists_nat_gt (|p|/((h-l)/4))
  refine ⟨k, fun j hj => (div_lt_iff₀ pos).mp (high.trans_le ?_)⟩
  have bound : k ≤ v^j :=
    hj.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left vbig j))
  exact_mod_cast bound

private theorem inside (i j : ℕ) (vp : 0 < v)
    (small : |p| < (v:ℚ)^j*((h-l)/4))
    (lo : l+(h-l)/4 < y-u^i/(v:ℚ)^j*(x-p))
    (hi : y-u^i/(v:ℚ)^j*(x-p) < h-(h-l)/4) :
    v^j*l < (v:ℚ)^j*y-rise u p x i ∧ (v:ℚ)^j*y-rise u p x i < v^j*h := by
  have pos : 0 < (v:ℚ)^j := by positivity
  have left := mul_lt_mul_of_pos_left lo pos
  have right := mul_lt_mul_of_pos_left hi pos
  rw [mul_sub, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ pos.ne'] at left right
  unfold rise
  constructor <;> linarith only [left, right, small, le_abs_self p, neg_le_abs p]

/-- An exact hit in the prescribed count classes using only an expansion
followed by a block of digits. Bounds on the two counts are arbitrary. -/
theorem land (big : 1 < u) (wide : 1 < v) (apart : Apart u v)
    (solid : Solid v D l h N) (room : l < h)
    (side : p < x ∧ h < y ∨ x < p ∧ y < l)
    (a b start : ℕ) (step : 0 < m)
    (align : ∀ i j : ℕ, start ≤ i → start ≤ j →
      ∃ z : ℤ, (v:ℚ)^(m*j+b)*y-rise u p x (m*i+a) = z) :
    ∃ i j : ℕ, start ≤ i ∧ start ≤ j ∧
      Write v D (rise u p x (m*i+a)) (m*j+b) y := by
  obtain ⟨left, right, pos, lt, range⟩ := margin room side
  obtain ⟨k, small⟩ := buffer wide p room
  obtain ⟨i, j, ci, cj, lo, hi⟩ :=
    independentRatios big wide apart a b (start+N+k) step pos lt
  have ij : start ≤ i := by omega
  have jj : start ≤ j := by omega
  have far : start+N+k ≤ m*j+b := cj.trans
    ((Nat.le_mul_of_pos_left j step).trans (Nat.le_add_right _ _))
  obtain ⟨z, hz⟩ := align i j ij jj
  obtain ⟨low, high⟩ := range _ lo hi
  have both := inside (m*i+a) (m*j+b) (by omega : 0 < v)
    (small _ (by omega)) low high
  rw [hz] at both
  exact ⟨i, j, ij, jj, solid _ (by omega) _ _ z hz both.1 both.2⟩

end MatrixMortality.DigitWindow
