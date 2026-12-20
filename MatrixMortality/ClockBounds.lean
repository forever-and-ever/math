import MatrixMortality.ClockFace
import MatrixMortality.ClockSignal

/-!
# Real bounds on the crossed clocks

The real image excludes long constant runs at large addresses. At a
premature change of bit it either excludes the whole image or forces
a long alternating prefix.
-/

namespace MatrixMortality.Crossed

theorem rate_pos : 0 < rate := by norm_num [rate]

variable {w : List Bool} {x y t : ℚ} {u n : ℕ} {b : Bool}

private theorem fall_order (hy : 0 ≤ y) (h : y < x) : lead rate x < lead rate y := by
  have hr := rate_pos
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left h (by positivity)) _)

private theorem turn_order (hy : 0 < y) (h : y < x) : turn rate x < turn rate y := by
  have hr := rate_pos
  have hx := hy.trans h
  unfold turn
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num [rate]
  linarith

theorem eight_left (w : List Bool) :
    orbit rate (false :: false :: false :: false :: false :: false :: false :: false :: w)
      < 4/5 := by
  have h₁ := fall_order (y := 0) le_rfl (orbit_pos rate_pos (false :: w))
  have h₂ := fall_order (orbit_pos rate_pos (false :: false :: w)).le h₁
  have h₃ := fall_order (by norm_num [lead, rate]) h₂
  have h₄ := fall_order (orbit_pos rate_pos (false :: false :: false :: false :: w)).le h₃
  have h₅ := fall_order (by norm_num [lead, rate]) h₄
  have h₆ := fall_order
    (orbit_pos rate_pos (false :: false :: false :: false :: false :: false :: w)).le h₅
  have h₇ := fall_order (by norm_num [lead, rate]) h₆
  exact lt_trans h₇ (by norm_num [lead, rate])

private theorem base_right (w : List Bool) :
    rate^2/(1+rate^2) < orbit rate (true :: w) := by
  have hr := rate_pos
  have hx := orbit_pos rate_pos w
  rw [orbit, turn, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num [rate]
  linarith

private theorem six_right (w : List Bool) :
    6/5 < orbit rate (true :: true :: true :: true :: true :: true :: w) := by
  have h₁ := base_right (true :: w)
  have h₂ := turn_order (by norm_num [rate]) h₁
  have h₃ := turn_order (orbit_pos rate_pos (true :: true :: true :: w)) h₂
  have h₄ := turn_order (by norm_num [turn, rate]) h₃
  have h₅ := turn_order (orbit_pos rate_pos (true :: true :: true :: true :: true :: w)) h₄
  exact lt_trans (by norm_num [turn, rate]) h₅

theorem eight_right (w : List Bool) :
    6/5 < orbit rate (true :: true :: true :: true :: true :: true :: true :: true :: w) :=
  six_right (true :: true :: w)

private theorem growth (n k : ℕ) :
    span rate ^ n / rate ^ k ≤ span rate ^ (n+1) / rate ^ (k+3) := by
  have hr := rate_pos
  have hs : 0 < span rate := by norm_num [span, tri, rate]
  rw [pow_succ, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have inc : rate^3 ≤ span rate := by norm_num [span, tri, rate]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left inc (pow_nonneg hs.le n)) (pow_nonneg hr.le k))

theorem above (m k : ℕ) (h : m ≤ n) (hu : u ≤ k+3*(n-m)) :
    span rate ^ m / rate ^ k ≤ span rate ^ n / rate ^ u := by
  have hr := rate_pos
  have hs : 0 < span rate := by norm_num [span, tri, rate]
  refine le_trans ?_ (div_le_div_of_nonneg_left (pow_nonneg hs.le n) (pow_pos hr u)
    (pow_le_pow_right₀ (by norm_num [rate]) hu))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  clear hu h
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact le_trans ih (growth (m+j) (k+3*j))

theorem nearby (h : Reads rate w t) (ht : 32 < t ∨ t < -32) :
    4/5 < orbit rate w ∧ orbit rate w < 6/5 := by
  have eq := h
  unfold Reads at eq
  generalize orbit rate w = x at eq ⊢
  norm_num [rate] at eq
  rcases ht with ht | ht
  · constructor
    · exact lt_of_mul_lt_mul_left (a := t+rate^2)
        (by norm_num [rate]; linarith) (by norm_num [rate]; linarith)
    · exact lt_of_mul_lt_mul_left (a := t+rate^2)
        (by norm_num [rate]; linarith) (by norm_num [rate]; linarith)
  · constructor
    · exact lt_of_mul_lt_mul_left (a := -(t+rate^2))
        (by norm_num [rate]; linarith) (by norm_num [rate]; linarith)
    · exact lt_of_mul_lt_mul_left (a := -(t+rate^2))
        (by norm_num [rate]; linarith) (by norm_num [rate]; linarith)

theorem Reads.close (h : Reads rate w (t+polarity b*span rate^n/rate^u))
    (ht : 0 ≤ t ∧ t ≤ 1) (hn : 3 ≤ n) (hu : u+3 ≤ 3*n) :
    4/5 < orbit rate w ∧ orbit rate w < 6/5 := by
  have h₀ := above 3 6 hn (show u ≤ 6+3*(n-3) by omega)
  have h₁ : 47 < span rate^n/rate^u := lt_of_lt_of_le (by norm_num [span, tri, rate]) h₀
  refine nearby h ?_
  cases b
  · left
    simp only [polarity, Bool.false_eq_true, ↓reduceIte, one_mul]
    linarith
  · right
    simp only [polarity, ↓reduceIte, neg_one_mul, neg_div]
    linarith

theorem Reads.low_gate (h : Reads rate (false :: true :: w) t) (ht : 8 < t) : False := by
  have lower : 1/2 < orbit rate (false :: true :: w) := by
    have eq := h
    unfold Reads at eq
    generalize orbit rate (false :: true :: w) = x at eq ⊢
    refine lt_of_mul_lt_mul_left (a := t+rate^2) ?_ ?_
    · norm_num [rate] at eq ⊢
      linarith
    · norm_num [rate]
      linarith
  have px := orbit_pos rate_pos w
  have upper : orbit rate (false :: true :: w) < 1/2 := by
    simp only [orbit, lead, turn]
    generalize orbit rate w = x at px ⊢
    norm_num [rate]
    field_simp
    linarith
  exact lt_asymm lower upper

theorem Reads.left_change
    (h : Reads rate (false :: true :: w) (t+polarity false*span rate^n/rate^u))
    (ht : 0 ≤ t) (hn : 2 ≤ n) (hu : u+1 = 3*n) : False := by
  have h₀ := above 2 5 hn (show u ≤ 5+3*(n-2) by omega)
  have h₁ : 8 < span rate^n/rate^u := lt_of_lt_of_le (by norm_num [span, tri, rate]) h₀
  refine h.low_gate ?_
  simp only [polarity, Bool.false_eq_true, ↓reduceIte, one_mul]
  linarith

private theorem force_pair (h : 13/2 < 1/orbit rate w) :
    ∃ v, w = false :: true :: v := by
  have small := (lt_div_iff₀ (orbit_pos rate_pos w)).mp h
  match w with
  | [] => norm_num [orbit] at small
  | true :: v =>
    have big := base_right v
    norm_num [rate] at big small
    linarith
  | [false] => norm_num [orbit, lead, rate] at small
  | false :: false :: v =>
    have big := fall_order (orbit_pos rate_pos (false :: v)).le
      (fall_order (y := 0) le_rfl (orbit_pos rate_pos v))
    change lead rate (lead rate 0) < orbit rate (false :: false :: v) at big
    have bound : 2/13 < lead rate (lead rate 0) := by norm_num [lead, rate]
    linarith
  | false :: true :: v => exact ⟨v,rfl⟩

private theorem peeling (w : List Bool) :
    1/orbit rate (false :: true :: w) = rate*(1/orbit rate w)+(rate^2-rate+1) := by
  have px := orbit_pos rate_pos w
  simp only [orbit, lead, turn]
  generalize orbit rate w = x at px ⊢
  norm_num [rate]
  field_simp
  ring

theorem force_volley (h : 39/4*rate^n-13/4 < 1/orbit rate w) :
    ∃ v, w = Jet.volley false (n+1) v := by
  induction n generalizing w with
  | zero =>
    obtain ⟨v,hv⟩ := force_pair (w := w) (by norm_num at h ⊢; exact h)
    exact ⟨v,hv⟩
  | succ n ih =>
    have hr : 1 ≤ rate^(n+1) := one_le_pow₀ (by norm_num [rate])
    obtain ⟨w,rfl⟩ := force_pair (w := w) (by linarith)
    have step := h
    rw [peeling, pow_succ] at step
    have tail : 39/4*rate^n-13/4 < 1/orbit rate w := by
      unfold rate at step ⊢
      linarith
    obtain ⟨v,hv⟩ := ih tail
    exact ⟨v,by rw [hv]; rfl⟩

theorem Reads.recoil {a : ℚ}
    (h : Reads rate (true :: false :: w) (t+polarity true*a/rate)) :
    1/orbit rate w = (a-rate*(t+rate^2))/tri rate := by
  have px := orbit_pos rate_pos w
  have eq := h
  simp only [polarity, ↓reduceIte, Reads, orbit, turn, lead] at eq
  generalize orbit rate w = x at px eq ⊢
  norm_num [rate, tri] at eq ⊢
  field_simp at eq ⊢
  linarith

theorem Reads.two_pairs
    (h : Reads rate (true :: false :: w) (t+polarity true*span rate^2/rate^1))
    (ht : t ≤ 1) : ∃ v, w = false :: true :: false :: true :: v := by
  refine force_volley (n := 1) ?_
  rw [recoil (a := span rate^2) (w := w) (t := t) (by simpa using h)]
  norm_num [rate, span, tri]
  linarith

private theorem reach (n : ℕ) (ht : 0 ≤ t ∧ t ≤ 1) :
    11*rate^(3*(n+3)+1)-4 < (span rate^(n+3+1)-rate*(t+rate^2))/tri rate := by
  induction n with
  | zero =>
    norm_num [rate, span, tri]
    linarith
  | succ n ih =>
    have step := mul_lt_mul_of_pos_left ih (show 0 < rate^3 by norm_num [rate])
    rw [show 3*(n.succ+3)+1 = 3*(n+3)+1+3 by omega, pow_add,
      show n.succ+3+1 = n+3+1+1 by omega, pow_succ (span rate) (n+3+1)]
    have lower : 50 ≤ span rate^(n+3+1) := le_trans
      (show 50 ≤ span rate^2 by norm_num [rate, span, tri])
      (pow_le_pow_right₀ (by norm_num [rate, span, tri]) (by omega))
    generalize span rate^(n+3+1) = a at step lower ⊢
    norm_num [rate, span, tri] at step ⊢
    linarith

theorem Reads.many_pairs
    (h : Reads rate (true :: false :: w) (t+polarity true*span rate^(n+1)/rate^1))
    (ht : 0 ≤ t ∧ t ≤ 1) (hn : 3 ≤ n) :
    ∃ v, w = Jet.volley false (3*n+2) v := by
  refine force_volley (n := 3*n+1) ?_
  rw [recoil (a := span rate^(n+1)) (w := w) (t := t) (by simpa using h)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 j]
  have step := reach j ht
  have large : 1 ≤ rate^(3*(j+3)+1) := one_le_pow₀ (by norm_num [rate])
  linarith

end MatrixMortality.Crossed
