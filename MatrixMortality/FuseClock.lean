import MatrixMortality.FuseSlot
import Mathlib.Algebra.Order.Field.Basic

/-!
# Two clocks for the continued-fraction digit

A single costs one unit of time. A pair costs two but multiplies
the load by 16641 before the next reading. At one unit left a pair
would have to pay 1 in place of its final zero.
-/

namespace MatrixMortality.Fuse

/-- Displacement before scaling by the time remaining. -/
def Slot.load (a : Slot) := -880529/4096 - 169/64*((a.gap : ℚ)+a.shift)

/-- Affine chart in which both clock operations contract. -/
def level (a : Slot) (n : ℕ) (s : ℚ) := s + (-13545/64)^n * a.load

/-- Point in the physical coordinate at the start of the clock. -/
def target (a : Slot) (n : ℕ) (s : ℚ) :=
  1 + 169/(64*(level a n s-1))

/-- Excess after subtracting 211. -/
def leak (a : Slot) (n : ℕ) (s : ℚ) :=
  -2289105/(4096*level a n s+6720)

variable {s : ℚ} {a b : Slot} {n : ℕ}

private theorem distance (a : Slot) (n : ℕ) (h : Bias s) :
    level a n s < -10000 ∨ 10000 < level a n s := by
  have height : (10000 : ℚ) ≤ a.gap := by exact_mod_cast a.tall
  have tilt : -43 ≤ a.shift := by
    rcases a.mode with p | p
    · exact p.lo
    · linarith only [p.lo]
  have small : a.load < -11000 := by unfold Slot.load; linarith only [height,tilt]
  have big : 11000 < |(-13545/64 : ℚ)^n*a.load| := by
    rw [abs_mul, abs_pow]
    have lo : (1 : ℚ) ≤ |(-13545/64 : ℚ)|^n := one_le_pow₀ (by norm_num)
    exact lt_of_lt_of_le (lt_abs.mpr (.inr (by linarith only [small])))
      (le_mul_of_one_le_left (abs_nonneg _) lo)
  unfold level
  rcases lt_abs.mp big with hp | hm
  · exact .inr (by linarith only [hp,h.lo])
  · exact .inl (by linarith only [hm,h.hi])

private theorem away (a : Slot) (n : ℕ) (h : Bias s) :
    4096*level a n s+6720 ≠ 0 := by
  rcases distance a n h with e | e <;> linarith only [e]

theorem target_bounds (a : Slot) (n : ℕ) (h : Bias s) :
    98/100 ≤ target a n s ∧ target a n s ≤ 11/10 ∧ target a n s ≠ 1 := by
  have lt : |169/(64*(level a n s-1))| < (1/50 : ℚ) := by
    have span : 100000 < |64*(level a n s-1)| := by
      rw [lt_abs]
      rcases distance a n h with e | e
      · exact .inr (by linarith only [e])
      · exact .inl (by linarith only [e])
    rw [abs_div, div_lt_iff₀ (lt_trans (by norm_num) span)]
    rw [abs_of_pos (by norm_num : (0 : ℚ) < 169)]
    linarith only [span]
  have ht : level a n s-1 ≠ 0 := by
    rcases distance a n h with e | e <;> linarith only [e]
  unfold target
  obtain ⟨lo,hi⟩ := abs_lt.mp lt
  exact ⟨by linarith only [lo], by linarith only [hi],
    fun he => (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) ht))
      (add_eq_left.mp he)⟩

theorem target_miss (a : Slot) (n : ℕ) (h : Bias s) (r : Source) :
    target a n s ≠ r.point := by
  rcases r.isolated with e | e
  · exact e.symm ▸ (target_bounds a n h).2.2
  · exact ne_of_gt (by linarith only [e,(target_bounds a n h).1])

theorem target_ne (a : Slot) (n : ℕ) (h : Bias s) : target a n s ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num) (target_bounds a n h).1)

theorem target_fee (a : Slot) (n : ℕ) (h : Bias s) :
    fee (target a n s) = 211 + leak a n s := by
  have ht : level a n s-1 ≠ 0 := by
    rcases distance a n h with e | e <;> linarith only [e]
  have e : 64*(level a n s-1)*target a n s = 64*level a n s+105 := by
    rw [target, mul_add, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) ht)]
    ring
  have key : (4096*level a n s+6720)*leak a n s = -2289105 :=
    mul_div_cancel₀ _ (away a n h)
  have hx := target_ne a n h
  have he : (64*level a n s+105)*leak a n s = -2289105/64 := by
    linear_combination key / 64
  unfold fee
  rw [sub_eq_iff_eq_add, div_eq_iff (mul_ne_zero (by norm_num) hx)]
  have skew : 64*target a n s * (211 + leak a n s + 41/64) = 13545 := by
    refine mul_left_cancel₀ ht ?_
    linear_combination (211 + leak a n s + 41/64) * e + he
  exact (mul_comm _ _).trans skew |>.symm

theorem leak_step (a : Slot) (n : ℕ) (s : ℚ) :
    1 + leak a (n+1) s = target a n (single s) := by
  have e : 4096*level a (n+1) s+6720 =
      -13545*(64*(level a n (single s)-1)) := by
    unfold level single
    rw [pow_succ]
    ring
  unfold leak target
  rw [e, div_mul_eq_div_div]
  norm_num

private theorem open_fee (a : Slot) (h : Bias s) :
    fee (leak a 0 s) = a.gap+court s a.shift := by
  have key := away a 0 h
  have eq : 13545/(64*leak a 0 s) = -(4096*level a 0 s+6720)/10816 := by
    unfold leak
    field_simp
    ring
  rw [fee, eq]
  unfold level Slot.load court
  ring

theorem timeout (a : Slot) (h : Bias s) :
    0 < leak a 0 s ∧ leak a 0 s < 1 ∧
    fee (leak a 0 s) = a.gap+court s a.shift := by
  have l : a.shift ≥ -43 := by
    rcases a.mode with p | p
    · exact p.lo
    · linarith only [p.lo]
  have e : a.load < -1000 := by
    have t : (10000 : ℚ) ≤ a.gap := by exact_mod_cast a.tall
    unfold Slot.load
    linarith only [l,t]
  have hn : 4096*level a 0 s+6720 < -2289105 := by
    simp only [level, pow_zero, one_mul]
    linarith only [e,h.hi]
  have neg : 4096*level a 0 s+6720 < 0 := by linarith only [hn]
  exact ⟨div_pos_of_neg_of_neg (by norm_num) neg,
    (div_lt_iff_of_neg neg).mpr (by linarith only [hn]), open_fee a h⟩

theorem pair_step (h : Bias s) (n : ℕ) (t : b.load = 16641*a.load) :
    fee (target a (n+1) (single s)+128) = target b n (pair s) := by
  have hp := (target_bounds a (n+1) h.single).1
  have hx : 64*(target a (n+1) (single s)+128) ≠ 0 := by linarith only [hp]
  have hu : level a (n+1) (single s)-1 ≠ 0 := by
    rcases distance a (n+1) h.single with e | e <;> linarith only [e]
  have hv : level b n (pair s)-1 ≠ 0 := by
    rcases distance b n h.pair with e | e <;> linarith only [e]
  rw [fee, sub_eq_iff_eq_add, div_eq_iff hx]
  unfold target
  field_simp
  unfold level single pair
  rw [t, pow_succ]
  ring

theorem early_fee (h : Bias s) (t : b.load = 16641*a.load) :
    fee (fee (target a 0 (single s)+128) - 1) = b.gap+flank s b.shift := by
  have hp := (target_bounds a 0 h.single).1
  have hx : 64*(target a 0 (single s)+128) ≠ 0 := by linarith only [hp]
  have ha : level a 0 (single s)-1 ≠ 0 := by
    rcases distance a 0 h.single with e | e <;> linarith only [e]
  have he := (target_bounds a 0 h.single).2.2
  have hf : fee (target a 0 (single s)+128)-1 =
      (105*(1-target a 0 (single s)))/(64*(target a 0 (single s)+128)) := by
    unfold fee
    field_simp
    ring
  have ht : 1-target a 0 (single s) ≠ 0 := sub_ne_zero.mpr he.symm
  rw [hf, fee]
  have eq : 13545 / (64 * (105*(1-target a 0 (single s))/
      (64*(target a 0 (single s)+128)))) =
      129*(target a 0 (single s)+128)/(1-target a 0 (single s)) := by
    field_simp
    ring
  rw [eq, sub_eq_iff_eq_add, div_eq_iff ht]
  have tl : a.load = b.load/16641 := by rw [t]; ring
  unfold target
  field_simp
  unfold level single flank
  rw [tl, Slot.load]
  ring

private theorem restore {x : ℚ} (hn : x ≠ 0) (h : Local (fee x)) : Lane x := by
  have eq : 41+64*fee x = 13545/x := by
    unfold fee
    field_simp
    ring
  have v := Local.unit (d := 41) (by decide) h
  have u : Local (x/13545) := by
    have e : 1/(41+64*fee x) = x/13545 := by rw [eq]; simp
    rw [← e]
    simpa using v
  unfold Lane
  convert ((Local.num 211).sub h).mul u using 1
  unfold fee
  field_simp
  ring

theorem fuse (a : Slot) (h : Bias s) :
    0 < leak a 0 s ∧ leak a 0 s < 1 ∧ Lane (leak a 0 s) ∧
      ∃ k : ℤ, 4 ∣ k ∧ Seal (leak a 0 s) k := by
  obtain ⟨l,r,t⟩ := timeout a h
  obtain ⟨k,y,hk,hy,_,_,e⟩ := a.lane h
  have eq := t.trans e
  have hy' : Lane (leak a 0 s) := restore l.ne' (eq.symm ▸ (Local.nat k).add hy.localRat)
  refine ⟨l,r,hy',k,by exact_mod_cast hk,hy'.seal_iff.mpr ?_⟩
  unfold Lane at hy
  convert hy using 1
  rw [eq]
  push_cast
  ring

theorem target_lane (a : Slot) (n : ℕ) (h : Bias s) : Lane (target a n s) := by
  induction n generalizing s with
  | zero =>
    refine restore (target_ne a 0 h) ?_
    rw [target_fee a 0 h]
    exact (Local.num 211).add (fuse a h).2.2.1.localRat
  | succ n ih =>
    refine restore (target_ne a _ h) ?_
    rw [target_fee a _ h, show (211 : ℚ) = 210+1 by norm_num, add_assoc, leak_step]
    exact (Local.num 210).add (ih h.single).localRat

theorem final_seal (a : Slot) (h : Bias s) : Seal (target a 0 s) 211 := by
  refine (target_lane a 0 h).seal_iff.mpr ?_
  convert (show Local ((leak a 0 s-1)/64) from (fuse a h).2.2.1) using 1
  rw [target_fee a 0 h]
  push_cast
  ring

theorem step_fee (a : Slot) (n : ℕ) (h : Bias s) :
    fee (target a (n+1) s) = 210 + target a n (single s) := by
  rw [target_fee a _ h, ← leak_step]
  ring

theorem step_seal (a : Slot) (n : ℕ) (h : Bias s) : Seal (target a (n+1) s) 210 := by
  refine (target_lane a _ h).seal_iff.mpr ?_
  convert (show Local ((target a n (single s)-1)/64) from target_lane a n h.single) using 1
  rw [step_fee a _ h]
  push_cast
  ring

end MatrixMortality.Fuse
