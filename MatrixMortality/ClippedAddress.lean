import MatrixMortality.CheapBlocks

/-!
# Moving the translations of a positive affine word

Count from the end of an inverse word. At the translated step with n
translations left, replace the remaining rise count x by max(x,⌊dn⌋).
This keeps the address legal. The cost in the second depth now depends
on the difference between the peak height and the terminal height.
-/

namespace MatrixMortality.ClippedAddress

open Relation ReversePeaks

variable {d r s L K M Y H t T : ℝ}

/-- Remaining rises, with d the smallest ratio at a numerator prime. -/
noncomputable def clip (d : ℝ) (n x : ℕ) : ℕ := max x ⌊d*n⌋₊

/-- A valid address remains ordered and fits the original counts. -/
theorem legal (dp : 0 ≤ d) {n m x y u : ℕ} (nm : n ≤ m) (xy : x ≤ y)
    (total : y ≤ u) (room : d*m ≤ u) :
    clip d n x ≤ clip d m y ∧ clip d m y ≤ u := by
  have order : d*n ≤ d*m := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr nm) dp
  exact ⟨max_le_max xy (Nat.floor_mono order), max_le total (Nat.floor_le_of_le room)⟩

/-- At every changed position, both terms have nonnegative normalized
valuation at every numerator prime. -/
theorem integral {n x : ℕ} {p : ℝ} (dp : 0 ≤ d) (prime : d ≤ p)
    (moved : clip d n x ≠ x) : (x : ℝ) ≤ p*n ∧ (clip d n x : ℝ) ≤ p*n := by
  have large : x < ⌊d*n⌋₊ := lt_of_not_ge fun small => moved (max_eq_left small)
  have scale := Nat.floor_le (mul_nonneg dp (Nat.cast_nonneg (α := ℝ) n))
  have paid := scale.trans (mul_le_mul_of_nonneg_right prime (Nat.cast_nonneg n))
  rw [clip, max_eq_right large.le]
  exact ⟨(Nat.cast_le.mpr large.le).trans paid, paid⟩

/-- Price the edited term from the height before the original translation.
The unit loss allows for rounding the rise count down. -/
theorem cost {n x : ℕ} (ds : d ≤ s) (drift : s ≤ L)
    (peak : H + L*n - x ≤ Y) :
    (L-d)*(s*n - clip d n x - 1) ≤ (s-d)*(Y-H) := by
  have first : (x : ℝ) ≤ clip d n x := Nat.cast_le.mpr (le_max_left _ _)
  have second : (⌊d*n⌋₊ : ℝ) ≤ clip d n x := Nat.cast_le.mpr (le_max_right _ _)
  have low : d*n ≤ (clip d n x : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le.trans (add_le_add_left second 1)
  have drop : L*n - clip d n x - 1 ≤ Y-H := by linarith only [first, peak]
  linarith only [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr drift),
    mul_le_mul_of_nonneg_left drop (sub_nonneg.mpr ds)]

private theorem headroom {z : Point} (rp : 0 ≤ r) (mp : 0 ≤ M) (gap : r < L)
    (guard : Guard r L K z) (base : z.height - z.d ≤ M) :
    z.height ≤ M + (K+r*M)/(L-r) := by
  have size := max_le (show z.height ≤ M+z.d by linarith only [base])
    (add_nonneg mp z.dpos)
  have paid : L*z.d ≤ K + r*(M+z.d) :=
    guard.trans (add_le_add_right (mul_le_mul_of_nonneg_left size rp) K)
  have depth : z.d ≤ (K+r*M)/(L-r) :=
    (le_div_iff₀ (sub_pos.mpr gap)).mpr (by linarith only [paid])
  linarith only [base, depth]

private theorem stop (gap : r < L) (ds : d ≤ s) (drift : s < L) (tp : 0 ≤ t)
    (funds : (L-r)*(L-d)*(T+t+1) + t*(s-d)*(L-r+K) ≤
      ((L-r)*(L-d)-t*(s-d)*r)*M)
    {n x : ℕ} (peak : H + L*n - x ≤ M + (K+r*M)/(L-r))
    (price : H ≤ T + t*(s*n - clip d n x)) : H+1 ≤ M := by
  have rate := mul_pos (sub_pos.mpr gap) (sub_pos.mpr (ds.trans_lt drift))
  have charge := mul_le_mul_of_nonneg_left (cost ds drift.le peak)
    (mul_nonneg tp (sub_nonneg.mpr gap.le))
  have bill := mul_le_mul_of_nonneg_left price rate.le
  have balance := congrArg (fun z : ℝ => t*(s-d)*z)
    (mul_div_cancel₀ (K+r*M) (sub_ne_zero.mpr gap.ne'))
  by_contra! short
  have extra := mul_le_mul_of_nonneg_left short.le
    (mul_nonneg (mul_nonneg tp (sub_nonneg.mpr ds)) (sub_nonneg.mpr gap.le))
  linarith only [charge, bill, balance, funds, extra, mul_lt_mul_of_pos_left short rate]

/-- Keep the actual vertices in the path. Height and depths alone do
not determine which earlier translations can be edited. At a high
first-depth-zero endpoint the edited address supplies one term paying
the price, and its old position supplies the height inequality. -/
theorem bounded {α : Type*} (W : α → α → Prop) (p : α → Point) (start : α)
    (rp : 0 ≤ r) (kp : 0 ≤ K) (rs : r ≤ s) (ds : d ≤ s) (drift : s < L) (tp : 0 ≤ t)
    (rate : t*(s-d)*r < (L-r)*(L-d))
    (step : ∀ a b, W a b → Step r s L (p a) (p b) ∧ Guard r L K (p b))
    (edit : ∀ Y b, (p start).height ≤ Y →
      ReflTransGen (fun a b => W a b ∧ (p b).height ≤ Y) start b →
      (p b).d = 0 → T < (p b).height →
      ∃ n x : ℕ, (p b).height + L*n - x ≤ Y ∧
        (p b).height ≤ T + t*(s*n - clip d n x)) :
    ∃ B : ℝ, ∀ b, ReflTransGen W start b →
      (p b).height ≤ B ∧ (p b).d ≤ B ∧ (p b).e ≤ B := by
  let f := (L-r)*(L-d)*(T+t+1) + t*(s-d)*(L-r+K)
  let M := max (max (max 0 (p start).height) (T+1)) (f / ((L-r)*(L-d)-t*(s-d)*r))
  let Y := M + (K+r*M)/(L-r)
  have mp : 0 ≤ M := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have funds : f ≤ ((L-r)*(L-d)-t*(s-d)*r)*M :=
    (div_le_iff₀' (sub_pos.mpr rate)).mp (le_max_right _ _)
  have gap := rs.trans_lt drift
  have initial : (p start).height ≤ M := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have first : (p start).height ≤ Y := initial.trans (le_add_of_nonneg_right
    (div_nonneg (add_nonneg kp (mul_nonneg rp mp)) (sub_nonneg.mpr gap.le)))
  obtain ⟨B, bound⟩ := ReversePeaks.bounded (K := K) rp (rp.trans rs) (le_refl (0:ℝ))
    (by simpa using rp.trans_lt gap) drift.le
    (C := max 0 Y) (le_max_left _ _) (p start)
  refine ⟨B, fun b path => bound (p b) ?_⟩
  suffices kept : (p b).height - (p b).d ≤ M ∧
      ReflTransGen (fun a b => W a b ∧ (p b).height ≤ Y) start b ∧
      ReflTransGen (fun x y => Step r s L x y ∧ Guard r L K y ∧ score 0 y ≤ max 0 Y)
        (p start) (p b) from kept.2.2
  induction path with
  | refl => exact ⟨by linarith only [initial, (p start).dpos], .refl, .refl⟩
  | @tail a b _ edge ih =>
    obtain ⟨move, guard⟩ := step a b edge
    have base : (p b).height - (p b).d ≤ M := by
      cases move with
      | fall h down _ => linarith only [gap, h, le_max_left (p b).height 0, down, ih.1]
      | rise h down _ =>
        rcases (p a).dpos.eq_or_lt with zero | live
        · have cap : (p a).height+1 ≤ M := by
            rcases le_or_gt (p a).height T with low | high
            · exact le_max_of_le_left (le_max_of_le_right (add_le_add_left low 1))
            obtain ⟨n, x, peak, price⟩ := edit Y a first ih.2.1 zero.symm high
            exact stop gap ds drift tp funds peak price
          linarith only [cap, h, (p b).dpos]
        · linarith only [h, down live, ih.1]
    have size : (p b).height ≤ Y := headroom rp mp gap guard base
    have ceiling : score 0 (p b) ≤ max 0 Y := by
      simp only [score, zero_mul, add_zero]
      exact le_max_of_le_right size
    exact ⟨base, .tail ih.2.1 ⟨edge, size⟩, .tail ih.2.2 ⟨move, guard, ceiling⟩⟩

end MatrixMortality.ClippedAddress
