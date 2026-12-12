import MatrixMortality.Corner.Window

/-!
# Two superimposed marks cannot close the return

The compulsory last block contributes one mark of its own. A second
mark at the same cell advances the middle two waits by another b.
Beyond the middle triple both clocks then have gain r^(2b) relative
to the single mark. The discrepancy left by the triple is nonzero.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock

variable (p : Beacon)

/-- Read a compulsory mark and the actual bit in the same block. -/
def overlay (x : Bool) :=
  p.left 0 ++ [p.b-p.early 0, p.b*x.toNat+p.b, p.b*x.toNat+p.b+p.early 0] ++ p.right 0

theorem overlay_length (x : Bool) : (p.overlay x).length=p.b := by
  simpa [overlay,clock,focus] using p.clock_length 0 x

theorem overlay_digit (x : Bool) {i : ℕ} (small : i<p.b) :
    (p.overlay x).getD i 0 = p.program i + p.bump x i + p.bump true i := by
  have left := p.left_length 0
  have first := p.digit 0 x small
  rw [zero_mul,zero_add] at first
  rw [← first,overlay,clock]
  by_cases late : p.h+2 ≤ i
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp [focus]; omega),bump,if_neg (by omega)]
    simp [focus]
  · rw [List.getD_append _ _ _ _ (by simp; omega),
      List.getD_append (p.left 0 ++ p.focus 0 x) _ _ _ (by simp [focus]; omega)]
    by_cases low : i < (p.left 0).length
    · rw [List.getD_append _ _ _ _ low,List.getD_append _ _ _ _ low,bump,if_neg (by omega),
        add_zero]
    · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega)]
      rcases (by omega : i-(p.left 0).length=0 ∨ i-(p.left 0).length=1 ∨
          i-(p.left 0).length=2) with h|h|h
      · rw [h,bump,if_neg (by omega)]
        rfl
      · rw [h,bump,if_pos (by omega)]
        simp [focus]
      · rw [h,bump,if_pos (by omega)]
        simp [focus,add_right_comm]

theorem overlay_value (x : Bool) :
    value p.scale.r (p.overlay x) =
      value p.scale.r (p.clock 0 true)+p.marks p.scale.r [x] := by
  have left := p.left_length 0
  simp only [overlay,clock,value_append,List.length_append,focus,List.length_cons,
    List.length_nil,value,marks,weight,List.map_cons,List.map_nil,Bool.toNat_true,
    Nat.cast_add,Nat.cast_mul,Nat.cast_one,← left,pow_succ]
  ring

theorem single_overlay : p.overlay false=p.clock 0 true := by
  simp [overlay,clock,focus]

/-- The gain and the pulse of the clock with the second mark. -/
theorem double_overlay (fire : p.fire 0=some 1) :
    gain p.scale.r (p.overlay true) =
      (p.scale.r^p.b)^2*gain p.scale.r (p.clock 0 true) ∧
    p.b*pulse p.scale.r (p.overlay true)+p.bias p.scale.r ≠
      (p.scale.r^p.b)^2*(p.b*pulse p.scale.r (p.clock 0 true)+p.bias p.scale.r) := by
  let r := p.scale.r
  let X := r^p.b
  let a := p.focus 0 true
  let b := [p.b-1,p.b+p.b,p.b+p.b+1]
  have fired : p.early 0=1 := by simp [early,fire]
  have yes : p.overlay true=p.left 0 ++ b ++ p.right 0 := by simp [overlay,fired,b]
  have simple : a=[p.b-1,p.b,p.b+1] := by simp [a,focus,fired]
  have odd := neg_pow_of_odd r p.b_odd
  have gain_eq : gain r b=X^2*gain r a := by
    simp only [simple,b,gain_cons,pow_add,odd,X]
    ring
  have pos : 0<r := lt_trans zero_lt_one p.scale.big
  have more : r<X := by
    have := p.wide
    simpa [X] using pow_lt_pow_right₀ p.scale.big (show 1<p.b by omega)
  have problem : pulse r b - X^2*pulse r a ≠ (1-X^2)*rest r p.b := by
    have wide := p.wide
    have even := neg_pow_of_even r (show (p.b-1)%2=0 by have := p.b_odd; omega)
    have link : r^(p.b-1)*r=X := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have regular : (1-X^2)*rest r p.b= -X*(1+X) := by
      have unit : 1-X≠0 := p.scale.ne_one p.b_pos
      change (1-X^2)*(-X/(1-X))=_
      field_simp
      ring
    have large : 1<X := p.scale.big.trans more
    have short : 1+r-X-X^2<0 := by nlinarith
    have diff : pulse r b-X^2*pulse r a-(1-X^2)*rest r p.b =
        r^(p.b-1)*(1+X)*(1+r-X-X^2) := by
      rw [regular,simple]
      simp only [b,pulse,pow_add,pow_one,odd,even,← show X=r^p.b from rfl]
      linear_combination -(1+X)*link
    exact sub_ne_zero.mp (diff ▸ ne_of_lt (mul_neg_of_pos_of_neg (by positivity) short))
  rw [yes,clock]
  simp only [gain_append,pulse_append]
  change gain r (p.left 0)*gain r b*gain r (p.right 0) =
    X^2*(gain r (p.left 0)*gain r a*gain r (p.right 0)) ∧ _
  constructor
  · rw [gain_eq]; ring
  · intro bad
    have head : (p.b:ℚ)*(pulse r (p.left 0)+gain r (p.left 0)*rest r p.b) = -p.bias r := by
      have start := (p.left_score r 0 (p.scale.ne_one p.b_pos)).1
      simp [phase] at start
      rw [start,bias]
      ring
    have nz : (p.b:ℚ)*gain r (p.left 0)≠0 := by
      have := p.b_pos
      unfold gain
      have nr : -r≠0 := neg_ne_zero.mpr pos.ne'
      exact mul_ne_zero (by positivity) (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ nr))
    refine problem (mul_left_cancel₀ nz ?_)
    linear_combination bad-(1-X^2)*head-p.b*gain r (p.left 0)*pulse r (p.right 0)*gain_eq

end MatrixMortality.Echo.Beacon
