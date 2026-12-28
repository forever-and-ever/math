import MatrixMortality.DigitDebt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Separating two binary pulses

A pulse of size 2d must earn more than 2d rises. If it fails,
its output is close to a sum of at most 2d powers of the radix,
weighted by successive powers of the multiplier. The two sizes
2 and 512 cannot fail to arbitrarily high precision together.
-/

namespace MatrixMortality.BitPulse

open Filter Set Metric

open DigitDebt PositiveBasis

private def shift (n : ℚ) (s : ℤ) (z : ℚ) := n^s*z + gap n s

private theorem shift_add {n : ℚ} (nz : n ≠ 0) (one : n ≠ 1) (s t : ℤ) (z : ℚ) :
    shift n s (shift n t z) = shift n (s+t) z := by
  unfold shift gap
  rw [zpow_add₀ nz]
  field_simp [sub_ne_zero.mpr one]
  ring

/-- The increments are in reading order. Legality at two requires
that each division preserve integrality there. -/
def read (n r : ℚ) : List ℤ → ℚ → ℚ
  | [], z => z
  | b :: p, z => read n r p (shift n (-b) z / r)

private theorem changes {n r : ℚ} (nz : n ≠ 0) (live : r ≠ 0) (p : List ℤ) (x y : ℚ) :
    n^p.sum*r^p.length*(read n r p x - read n r p y) = x-y := by
  induction p generalizing x y with
  | nil => simp [read]
  | cons b p ih =>
    have step := ih (shift n (-b) x / r) (shift n (-b) y / r)
    simp only [read,List.sum_cons,List.length_cons,zpow_add₀ nz,pow_succ]
    rw [show n^b*n^p.sum*(r^p.length*r) = n^b*r*(n^p.sum*r^p.length) by ring,
      mul_assoc, step]
    unfold shift
    rw [zpow_neg]
    field_simp
    ring

/-- A decrease at the first position changes the output after the
entire delay by a factor independent of all intervening increments
except their sum. The exponent uses the original increment b. -/
theorem pulse {n r : ℚ} (nz : n ≠ 0) (one : n ≠ 1) (live : r ≠ 0)
    (b k : ℤ) (p : List ℤ) (z : ℚ) :
    n^(b+p.sum)*r^(p.length+1)*(read n r ((b-k) :: p) z - read n r (b :: p) z) =
      gap n k*((n-1)*z+1) := by
  have alter : read n r ((b-k) :: p) z = read n r (b :: p) (shift n k z) := by
    simp only [read, shift_add nz one, show -(b-k) = -b+k by omega]
  rw [alter]
  have same := changes nz live (b :: p) (shift n k z) z
  rw [show b+p.sum = (b :: p).sum by simp, show p.length+1 = (b :: p).length by simp, same]
  unfold shift gap
  field_simp [sub_ne_zero.mpr one]
  ring

variable {T C : Equiv.Perm ℚ} {n r c : ℚ} {e : ℕ}

private theorem address (f : Pair T C n r c e) (p : List ℤ) (s : ℤ)
    (rise : ∀ b ∈ p, b ≤ e) (paid : 0 ≤ s+p.sum) :
    ∃ a, Path n r e s p.length a ∧ ∀ z,
      shift n s z - (1-r)*a = r^p.length*shift n (s+p.sum) (read n r p z) := by
  induction p generalizing s with
  | nil => exact ⟨0,.stop (by simpa using paid),fun z => by simp [read]⟩
  | cons b p ih =>
    have tail : ∀ t ∈ p, t ≤ e := fun t ht => rise t (List.mem_cons_of_mem _ ht)
    have cost : 0 ≤ s+b+p.sum := by simpa [add_assoc] using paid
    obtain ⟨a,hp,trace⟩ := ih (s+b) tail cost
    refine ⟨_,.pay (add_le_add_right (rise b (by simp)) s) hp, fun z => ?_⟩
    have head : shift n s z - (1-r)*gap n (s+b) =
        r*shift n (s+b) (shift n (-b) z/r) := by
      have join : shift n (s+b) (shift n (-b) z) = shift n s z := by
        rw [shift_add f.nz f.one,add_neg_cancel_right]
      rw [← join]
      unfold shift
      field_simp [f.live]
      ring
    simp only [List.length_cons,List.sum_cons,read,← add_assoc,pow_succ']
    rw [mul_assoc, ← trace]
    linear_combination head

/-- From a signed reserve, a settled sequence of increments realizes
a forward word. The output of the normalized reader is the precise
residual address in coordinates at the last height. -/
theorem spell (f : Pair T C n r c e) (p : List ℤ) (s : ℤ)
    (rise : ∀ b ∈ p, b ≤ e) (paid : 0 ≤ s+p.sum) :
    ∃ m : ℕ, ∃ W a, (m : ℤ) = p.length*e+s ∧ Spell T C m p.length W ∧
      (∀ x : ℚ, W x = ((T^s : Equiv.Perm ℚ) x + a)/r^p.length) ∧
      ∀ z, n^s*z + gap n s - (1-r)*a =
        r^p.length*(n^(s+p.sum)*read n r p z + gap n (s+p.sum)) := by
  obtain ⟨a,path,trace⟩ := address f p s rise paid
  obtain ⟨m,W,count,word,act⟩ := spellSigned f path
  exact ⟨m,W,a,count,word,act,trace⟩

/-- A postponed rise, including an infinite postponement. -/
def Tail {K : Type*} [Field K] (r : K) (k : ℕ) : Set K :=
  insert 0 (range fun i : ℕ => r^(i+k))

/-- Pair consecutive rises in the reading after a pulse of size 2d. -/
def miss {K : Type*} [Field K] {d : ℕ} (n w : K) (x y : Fin d → K) : K :=
  ∑ i, (n^2)^i.val*(w - x i - n*y i)

private theorem realGap {u v : ℚ} (hu : |u| ≤ 2/3) (hv : |v| ≤ 2/3) :
    0 < 1-u*v ∧ 1/5 ≤ (1-v)/(1-u*v) ∧ |(u-1)/(1-u*v)| ≤ 3 := by
  have bound : |u*v| ≤ (2:ℚ)/3*(2/3) := by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) (by norm_num)
  have prod := abs_le.mp bound
  have pos : 0 < 1-u*v := by linarith
  refine ⟨pos, (le_div_iff₀ pos).mpr ?_, ?_⟩
  · linarith [(abs_le.mp hv).2]
  · rw [abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le]
    constructor
    · linarith [(abs_le.mp hu).1]
    · linarith [(abs_le.mp hu).2]

private theorem overshoot {d : ℕ} (size : 0 < d) {n w : ℚ} (hw : 1/5 ≤ w) (hn : |n| ≤ 3)
    {x y : Fin d → ℚ} (hx : ∀ i, |x i| ≤ (2/3)^8) (hy : ∀ i, |y i| ≤ (2/3)^8) :
    0 < miss n w x y := by
  have gap (i : Fin d) : 0 < w - x i - n*y i := by
    have h : |n*y i| ≤ 3*((2:ℚ)/3)^8 := by
      rw [abs_mul]
      exact mul_le_mul hn (hy i) (abs_nonneg _) (by norm_num)
    linarith only [hw, (abs_le.mp (hx i)).2, (abs_le.mp h).2]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (pow_nonneg (sq_nonneg _) _) (gap i).le)
    ⟨⟨0,size⟩, Finset.mem_univ _, ?_⟩
  simpa using gap ⟨0,size⟩

variable {K : Type*} [NormedField K] [CharZero K] {r : ℚ}

omit [CharZero K] in
private theorem liftPower (hr : |r| ≤ 2/3) {k : ℕ} {z : K} (hz : z ∈ Tail (r : K) k) :
    ∃ q : ℚ, (q : K) = z ∧ |q| ≤ (2/3)^k := by
  rcases hz with rfl | ⟨i,rfl⟩
  · exact ⟨0, by simp, by simp; positivity⟩
  · refine ⟨r^(i+k), by push_cast; rfl, ?_⟩
    rw [abs_pow, pow_add]
    have small := pow_le_one₀ (abs_nonneg r) (show |r| ≤ 1 by linarith) (n := i)
    exact (mul_le_of_le_one_left (by positivity) small).trans
      (pow_le_pow_left₀ (abs_nonneg _) hr _)

private theorem separate {d : ℕ} (size : 0 < d) (hr : |r| ≤ 2/3)
    {u v w : K} (hu : u ∈ Tail (r : K) 1) (hv : v ∈ Tail (r : K) 1)
    {x y : Fin d → K} (hx : ∀ i, x i ∈ Tail (r : K) 8) (hy : ∀ i, y i ∈ Tail (r : K) 8)
    (first : w - 1 - (u*w-1)*v = 0) : miss (u*w-1) w x y ≠ 0 := by
  obtain ⟨a,rfl,ha⟩ := liftPower hr hu
  obtain ⟨b,rfl,hb⟩ := liftPower hr hv
  obtain ⟨pos,small,big⟩ := realGap (u := a) (v := b) (by simpa using ha) (by simpa using hb)
  let s := (1-b)/(1-a*b)
  let n := (a-1)/(1-a*b)
  have den : 1-(a:K)*b ≠ 0 := by exact_mod_cast pos.ne'
  have wval : w = (s : K) := by
    dsimp [s]
    push_cast
    exact (eq_div_iff den).mpr (by linear_combination first)
  have nval : (a : K)*w-1 = (n : K) := by
    dsimp [n]
    push_cast
    exact (eq_div_iff den).mpr (by linear_combination (a : K)*first)
  choose f hf fx using fun i => liftPower hr (hx i)
  choose g hg gy using fun i => liftPower hr (hy i)
  have nonzero : ((miss n s f g : ℚ) : K) ≠ 0 := by
    exact_mod_cast (overshoot size small big fx gy).ne'
  rw [nval,wval]
  simpa only [miss, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, hf, hg] using nonzero

omit [CharZero K] in
private theorem compactTail {q : K} (hq : ‖q‖ < 1) (k : ℕ) : IsCompact (Tail q k) :=
  ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
    (tendsto_add_atTop_nat k)).isCompact_insert_range

/-- One precision works at every delay and unit input in the local
field. Use d = 256: the first term of that pulse has binary order 8. -/
theorem cutoff [ProperSpace K] {d : ℕ} (size : 0 < d) (hr : |r| ≤ 2/3)
    (localRadix : ‖(r : K)‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Tail (r : K) 1, ∀ v ∈ Tail (r : K) 1,
      ∀ w : K, ‖w‖ ≤ 1 → ∀ x y : Fin d → K,
        (∀ i, x i ∈ Tail (r : K) 8) → (∀ i, y i ∈ Tail (r : K) 8) →
        ε ≤ max ‖w - 1 - (u*w-1)*v‖ ‖miss (u*w-1) w x y‖ := by
  let S := Tail (r : K) 1
  let A := {x : Fin d → K | ∀ i, x i ∈ Tail (r : K) 8}
  let U := closedBall (0 : K) 1
  have hs : IsCompact S := compactTail localRadix 1
  have ha : IsCompact A := isCompact_pi_infinite fun _ => compactTail localRadix 8
  have hu : IsCompact U := isCompact_closedBall _ _
  have comp := hs.prod (hs.prod (hu.prod (ha.prod ha)))
  have zero : (0 : K) ∈ S := mem_insert _ _
  have nil : (0 : Fin d → K) ∈ A := fun _ => mem_insert _ _
  have small : (0 : K) ∈ U := by simp [U]
  let score (p : K × K × K × (Fin d → K) × (Fin d → K)) :=
    let n := p.1*p.2.2.1-1
    max ‖p.2.2.1 - 1 - n*p.2.1‖ ‖miss n p.2.2.1 p.2.2.2.1 p.2.2.2.2‖
  have cont : Continuous score := by
    unfold score miss
    fun_prop
  obtain ⟨⟨u,v,w,x,y⟩,⟨us,vs,wu,xa,ya⟩,minim⟩ :=
    comp.exists_isMinOn ⟨(0,0,0,0,0),zero,zero,small,nil,nil⟩ cont.continuousOn
  refine ⟨score (u,v,w,x,y), ?_, fun a ah b bh c ch f g fh gh =>
    isMinOn_iff.mp minim (a,b,c,f,g) ⟨ah,bh,by simpa [U] using ch,fh,gh⟩⟩
  by_cases h : w - 1 - (u*w-1)*v = 0
  · exact lt_max_of_lt_right (norm_pos_iff.mpr (separate size hr us vs xa ya h))
  · exact lt_max_of_lt_left (norm_pos_iff.mpr h)

end MatrixMortality.BitPulse
