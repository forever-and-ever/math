import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two addresses at a pulse

Normalize the long inverse return to have constant term one.
The sum of two finite addresses cannot land on the grid of
denominator (p+1)² unless both addresses stop at the first digit.
-/

namespace MatrixMortality.DialResidue

variable {p : ℕ}

private def high (p : ℕ) : ℚ := p+1
private def rim (p : ℕ) : ℚ := 2*p+1
private def rate (p : ℕ) : ℚ := p / (high p * rim p)
private def step (p : ℕ) : ℚ := (p / rim p)^2

/-- Normalized translation of a return word; the true digit is long. -/
def code (p : ℕ) : List Bool → ℚ
  | [] => 0
  | false :: w => -rate p * code p w
  | true :: w => 1 + step p * code p w

private def Local (p : ℕ) (x : ℚ) : Prop := ∃ a b : ℤ, (1 + (p:ℚ)*a)*x = b

private theorem Local.int (p : ℕ) (i : ℤ) : Local p i :=
  ⟨0, i, by simp⟩

private theorem Local.zero (p : ℕ) : Local p 0 := by
  simpa using Local.int p 0

private theorem Local.one (p : ℕ) : Local p 1 := by
  simpa using Local.int p 1

private theorem Local.scale (p : ℕ) : Local p p := by
  simpa using Local.int p p

private theorem Local.add {x y : ℚ} (a : Local p x) (b : Local p y) : Local p (x+y) := by
  obtain ⟨i, j, h⟩ := a
  obtain ⟨k, l, e⟩ := b
  refine ⟨i+k+p*i*k, (1+p*k)*j + (1+p*i)*l, ?_⟩
  push_cast
  linear_combination (1+(p:ℚ)*k)*h + (1+(p:ℚ)*i)*e

private theorem Local.mul {x y : ℚ} (a : Local p x) (b : Local p y) : Local p (x*y) := by
  obtain ⟨i, j, h⟩ := a
  obtain ⟨k, l, e⟩ := b
  refine ⟨i+k+p*i*k, j*l, ?_⟩
  push_cast
  linear_combination ((1+(p:ℚ)*k)*y)*h + (j:ℚ)*e

private theorem Local.neg {x : ℚ} (a : Local p x) : Local p (-x) := by
  obtain ⟨i, j, h⟩ := a
  exact ⟨i, -j, by rw [mul_neg, h, Int.cast_neg]⟩

private theorem Local.sq {x : ℚ} (a : Local p x) : Local p (x^2) := by
  rw [pow_two]
  exact a.mul a

private theorem high_pos (p : ℕ) : 0 < high p := by unfold high; positivity
private theorem rim_pos (p : ℕ) : 0 < rim p := by unfold rim; positivity

private theorem near (p : ℕ) : Local p (high p) :=
  (Local.scale p).add (Local.one p)

private theorem local_high (p : ℕ) : Local p (high p)⁻¹ := by
  refine ⟨1, 1, ?_⟩
  have a := high_pos p
  rw [Int.cast_one, mul_one, add_comm]
  exact mul_inv_cancel₀ a.ne'

private theorem local_rim (p : ℕ) : Local p (rim p)⁻¹ := by
  refine ⟨2, 1, ?_⟩
  rw [Int.cast_one, Int.cast_ofNat, mul_comm (p:ℚ), add_comm]
  exact mul_inv_cancel₀ (rim_pos p).ne'

private theorem local_code (p : ℕ) (w : List Bool) : Local p (code p w) := by
  induction w with
  | nil => exact Local.zero p
  | cons d w ih =>
    cases d with
    | false =>
      rw [code, rate, div_eq_mul_inv, mul_inv]
      exact (((Local.scale p).mul ((local_high p).mul (local_rim p))).neg).mul ih
    | true =>
      rw [code, step, div_eq_mul_inv]
      exact (Local.one p).add (((Local.scale p).mul (local_rim p)).sq.mul ih)

private theorem Local.no_unit (hp : 2 ≤ p) {x : ℚ} (a : Local p x) (h : p*x = 1) :
    False := by
  obtain ⟨i, j, e⟩ := a
  have eq : (p:ℤ)*(j-i) = 1 := by
    have t : (p:ℚ)*(j-i) = 1 := by linear_combination (1+(p:ℚ)*i)*h - (p:ℚ)*e
    exact_mod_cast t
  have pos : (1:ℤ) < p := by omega
  by_cases r : j-i ≤ 0
  · have bad := mul_nonpos_of_nonneg_of_nonpos (le_trans zero_le_one pos.le) r
    omega
  · have big := le_mul_of_one_le_right (le_trans zero_le_one pos.le) (by omega : 1 ≤ j-i)
    omega

private theorem Local.lock {x : ℚ} (a : Local p x)
    (small : -1 < x ∧ x < 1) {i : ℤ} (eq : (p:ℚ)^2*x = i) : x = 0 := by
  obtain ⟨k, j, h⟩ := a
  let z : ℤ := (1-p*k)*j + k^2*i
  have fixed : x = z := by
    unfold z
    push_cast
    linear_combination (1-(p:ℚ)*k)*h + (k:ℚ)^2*eq
  have lower : (-1:ℚ) < z := small.1.trans_eq fixed
  have upper : (z:ℚ) < 1 := fixed.symm.trans_lt small.2
  have l : (-1:ℤ) < z := by exact_mod_cast lower
  have r : z < 1 := by exact_mod_cast upper
  rw [fixed, show z = 0 by omega, Int.cast_zero]

private theorem sizes (hp : 2 ≤ p) :
    0 < rate p ∧ rate p ≤ 2/15 ∧ 0 ≤ step p ∧ step p ≤ 1/4 := by
  have a : (2:ℚ) ≤ p := by exact_mod_cast hp
  have h := high_pos p
  have r := rim_pos p
  unfold rate step
  refine ⟨by positivity, ?_, sq_nonneg _, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold high rim
    nlinarith [sq_nonneg ((p:ℚ)-2)]
  · rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold rim
    nlinarith

private theorem window (hp : 2 ≤ p) (w : List Bool) :
    -(4/3)*rate p ≤ code p w ∧ code p w ≤ 4/3 := by
  obtain ⟨a, b, u, v⟩ := sizes hp
  induction w with
  | nil => rw [code]; constructor <;> linarith
  | cons d w ih =>
    have lo : -(1/5) ≤ code p w := by linarith [ih.1]
    cases d with
    | false =>
      rw [code]
      constructor
      · linarith [mul_le_mul_of_nonneg_left ih.2 a.le]
      · linarith [mul_le_mul_of_nonneg_left lo a.le]
    | true =>
      rw [code]
      constructor
      · linarith [mul_le_mul_of_nonneg_left lo u]
      · linarith [mul_le_mul_of_nonneg_left ih.2 u]

private theorem coarse (hp : 2 ≤ p) (w : List Bool) :
    -(1/5) ≤ code p w ∧ code p w ≤ 4/3 :=
  ⟨by linarith [(window hp w).1, (sizes hp).2.1], (window hp w).2⟩

private theorem leading (hp : 2 ≤ p) (w : List Bool) :
    0 < code p (true :: w) := by
  obtain ⟨_, _, h, v⟩ := sizes hp
  rw [code]
  linarith [mul_le_mul_of_nonneg_left (coarse hp w).1 h]

private theorem apart (hp : 2 ≤ p) {a : ℚ} (ha : Local p a) (w u : List Bool)
    (e : a * code p (false :: w) + code p (true :: u) = 0) : False := by
  have l := ((ha.mul ((local_high p).mul (local_rim p))).mul (local_code p w)).add
    (((Local.scale p).mul (local_rim p).sq).mul (local_code p u)).neg
  refine l.no_unit hp ?_
  have r := rim_pos p
  have h := high_pos p
  have form : a * (-((p:ℚ) / (high p * rim p)) * code p w) +
      (1 + ((p:ℚ)/rim p)^2 * code p u) = 0 := e
  have cleared := form
  field_simp at cleared ⊢
  linarith only [cleared]

private theorem cancel (hp : 2 ≤ p) {a : ℚ} (ha : Local p a)
    (hi : Local p a⁻¹) (pos : 0 < a) (w u : List Bool)
    (e : a * code p w + code p u = 0) : code p w = 0 ∧ code p u = 0 := by
  induction w generalizing u with
  | nil =>
    exact ⟨rfl, by simpa [code] using e⟩
  | cons d w ih =>
    cases u with
    | nil =>
      have z : a * code p (d :: w) = 0 := by simpa [code] using e
      exact ⟨(mul_eq_zero.mp z).resolve_left pos.ne', rfl⟩
    | cons b u =>
      cases d <;> cases b
      · have same : a * code p w + code p u = 0 := by
          refine mul_left_cancel₀ (neg_ne_zero.mpr (sizes hp).1.ne') ?_
          rw [mul_zero, mul_add, mul_left_comm]
          exact e
        obtain ⟨l, r⟩ := ih u same
        simp only [code, l, r, mul_zero, and_self]
      · exact False.elim (apart hp ha w u e)
      · refine False.elim (apart hp hi u w ?_)
        refine mul_left_cancel₀ pos.ne' ?_
        rw [mul_add, mul_inv_cancel_left₀ pos.ne', mul_zero, add_comm]
        exact e
      · exact False.elim ((add_pos (mul_pos pos (leading hp w)) (leading hp u)).ne' e)

private def cut (p : ℕ) : ℚ := 1 / (2 * rim p)

private def Shape (p : ℕ) (x : ℚ) : Prop :=
  ∃ i j : ℤ, ∃ y : ℚ, Local p y ∧ -cut p < y ∧ y < 1/2 ∧
    (high p)^2 * x = (high p)^2 * i + p*j + (p:ℚ)^2*y ∧
    (y < cut p → ∃ a : ℚ, ∃ w : List Bool, 0 < a ∧ Local p a ∧ Local p a⁻¹ ∧
      y * (rim p)^2 = a * code p w ∧ x = i + (p:ℚ)^2/(high p)^2*y ∧ (i = 0 ∨ i = 1))

private theorem blank (p : ℕ) : Shape p 0 := by
  have h := rim_pos p
  have pos : 0 < cut p := by unfold cut; positivity
  refine ⟨0, 0, 0, Local.zero p, neg_lt_zero.mpr pos, by norm_num, by simp, ?_⟩
  intro _
  exact ⟨1, [], one_pos, Local.one _, by simpa using Local.one p, by simp [code],
    by simp, .inl rfl⟩

private theorem short_pair (hp : 2 ≤ p) (w : List Bool) :
    Shape p (code p (false :: false :: w)) := by
  let y := code p w * ((rim p)⁻¹)^2
  have r : 5 ≤ rim p := by unfold rim; have := (show (2:ℚ) ≤ p by exact_mod_cast hp); linarith
  have h := high_pos p
  have t := rim_pos p
  have bound := coarse hp w
  have l : -cut p < y := by
    unfold cut y
    field_simp
    nlinarith [bound.1]
  have u : y < 1/2 := by
    unfold y
    field_simp
    nlinarith [bound.2]
  refine ⟨0, 0, y, (local_code p w).mul (local_rim p).sq, l, u, ?_, ?_⟩
  · unfold y
    simp only [code, rate, Int.cast_zero]
    field_simp
    ring
  intro _
  refine ⟨1, w, one_pos, Local.one _, by simpa using Local.one p, ?_, ?_, .inl rfl⟩
  · unfold y
    field_simp
  · unfold y
    simp only [code, rate, Int.cast_zero]
    field_simp
    ring

private theorem long_pair (hp : 2 ≤ p) (w : List Bool) :
    Shape p (code p (true :: w)) := by
  let y := (high p)^2 * ((rim p)⁻¹)^2 * code p w
  have a : (2:ℚ) ≤ p := by exact_mod_cast hp
  have h := high_pos p
  have t := rim_pos p
  have l : -cut p < y := by
    have est := mul_le_mul_of_nonneg_left (window hp w).1
      (by positivity : 0 ≤ (high p)^2 * ((rim p)⁻¹)^2)
    refine lt_of_lt_of_le ?_ est
    unfold cut rate
    field_simp
    unfold high rim
    nlinarith
  have u : y < 1/2 := by
    have est := mul_le_mul_of_nonneg_left (window hp w).2
      (by positivity : 0 ≤ (high p)^2 * ((rim p)⁻¹)^2)
    refine lt_of_le_of_lt est ?_
    field_simp
    unfold high rim
    nlinarith [sq_nonneg ((p:ℚ)-2)]
  refine ⟨1, 0, y, ((near p).sq.mul (local_rim p).sq).mul (local_code p w), l, u, ?_, ?_⟩
  · unfold y
    simp only [code, step, Int.cast_one, Int.cast_zero]
    field_simp
    ring
  intro _
  refine ⟨(high p)^2, w, by positivity, (near p).sq, ?_, ?_, ?_, .inr rfl⟩
  · rw [← inv_pow]
    exact (local_high p).sq
  · unfold y
    field_simp
  · unfold y
    simp only [code, step, Int.cast_one]
    field_simp

private theorem mixed_pair (hp : 2 ≤ p) (w : List Bool) :
    Shape p (code p (false :: true :: w)) := by
  let y := (rim p)⁻¹ + -(high p*p*((rim p)⁻¹)^3 * code p w)
  have a : (2:ℚ) ≤ p := by exact_mod_cast hp
  have h := high_pos p
  have t := rim_pos p
  have pos : 0 < cut p := by unfold cut; positivity
  have low : cut p ≤ y := by
    have est := mul_le_mul_of_nonneg_left (window hp w).2
      (by positivity : 0 ≤ high p*p*((rim p)⁻¹)^3)
    refine le_trans ?_ (add_le_add_right (neg_le_neg est) (rim p)⁻¹)
    unfold cut
    field_simp
    unfold high rim
    nlinarith
  have upper : y < 1/2 := by
    have est := mul_le_mul_of_nonneg_left (coarse hp w).1
      (by positivity : 0 ≤ high p*p*((rim p)⁻¹)^3)
    refine lt_of_le_of_lt (add_le_add_right (neg_le_neg est) (rim p)⁻¹) ?_
    field_simp
    unfold high rim
    nlinarith [show (0:ℚ) ≤ (p:ℚ)^3 by positivity, sq_nonneg ((p:ℚ)-2)]
  have cube : Local p ((rim p)⁻¹ ^ 3) := by
    rw [pow_succ]
    exact (local_rim p).sq.mul (local_rim p)
  have place := (local_rim p).add
    ((((near p).mul (Local.scale p)).mul cube).mul (local_code p w)).neg
  refine ⟨0, -1, y, place, (neg_lt_self pos).trans_le low, upper, ?_, ?_⟩
  · unfold y
    simp only [code, step, rate, Int.cast_zero, Int.cast_neg, Int.cast_one]
    field_simp
    unfold high rim
    ring
  · exact fun bad => False.elim (bad.not_ge low)

private theorem shape (hp : 2 ≤ p) (w : List Bool) : Shape p (code p w) := by
  match w with
  | [] => exact blank p
  | [false] => simpa only [code, mul_zero] using blank p
  | false :: false :: u => exact short_pair hp u
  | true :: u => exact long_pair hp u
  | false :: true :: u => exact mixed_pair hp u

/-- If two normalized translations sum to a multiple of 1/(p+1)²,
each is zero or one. The integer p need not be prime. -/
theorem grid (hp : 2 ≤ p) (w u : List Bool) (i : ℤ)
    (eq : ((p:ℚ)+1)^2 * (code p w + code p u) = i) :
    (code p w = 0 ∨ code p w = 1) ∧ (code p u = 0 ∨ code p u = 1) := by
  obtain ⟨j, a, x, ex, lx, hx, sx, fx⟩ := shape hp w
  obtain ⟨k, b, y, ey, ly, hy, sy, fy⟩ := shape hp u
  have cap : cut p < 1/2 := by
    have r := rim_pos p
    unfold cut
    field_simp
    unfold rim
    have := (show (2:ℚ) ≤ p by exact_mod_cast hp)
    linarith
  have zero : x+y = 0 := by
    refine (ex.add ey).lock ⟨by linarith, by linarith⟩
      (i := i - ((p:ℤ)+1)^2*(j+k) - p*(a+b)) ?_
    push_cast
    have u₁ := sx
    have u₂ := sy
    unfold high at u₁ u₂
    linear_combination eq - u₁ - u₂
  obtain ⟨c, l, cp, cl, ci, xc, wx, bit⟩ := fx (by linarith)
  obtain ⟨d, m, dp, dl, di, yd, uy, last⟩ := fy (by linarith)
  have same : d⁻¹*c*code p l + code p m = 0 := by
    refine mul_left_cancel₀ dp.ne' ?_
    rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel_left₀ dp.ne', ← xc, ← yd, ← add_mul, zero,
      zero_mul]
  have clean : Local p (d⁻¹*c)⁻¹ := by
    rw [mul_inv, inv_inv]
    exact dl.mul ci
  have left := (cancel hp (di.mul cl) clean (by positivity) l m same).1
  have z : x = 0 := by
    have t := rim_pos p
    exact (mul_eq_zero.mp (xc.trans (by rw [left, mul_zero]))).resolve_right (by positivity)
  have v : y = 0 := by linarith
  rw [wx, uy, z, v, mul_zero, add_zero, add_zero]
  exact ⟨by exact_mod_cast bit, by exact_mod_cast last⟩

end MatrixMortality.DialResidue
