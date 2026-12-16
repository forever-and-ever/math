import MatrixMortality.ReturnTrap

/-!
# Exposing one digit at a time

The pending digits are part of the actual expansion. The finite
calculation sees them only as their first coefficients cross place eight.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Apply the remaining digits at spacing seven. -/
def paint : ℕ → Jet → List ℤ → Jet
  | _, p, [] => p
  | k, p, d::ds => paint (k+7) (digit p k d) ds

/-- The sole adjacency condition used by the finite calculation. -/
def Safe (d : ℤ) : List ℤ → Prop
  | [] => True
  | e::es => (d < 0 → -1 ≤ e) ∧ Safe e es

variable {p r : Jet} {k i m : ℕ} {e d : ℤ} {ds rest : List ℤ}

theorem paint_early (p : Jet) (ds : List ℤ) {j k : ℕ} (hj : j < k) :
    paint k p ds j = p j := by
  induction ds generalizing k p with
  | nil => rfl
  | cons d ds ih =>
    rw [paint,ih _ (show j < k+7 by omega)]
    simp [digit,not_le.mpr hj]

theorem shave_paint (p : Jet) (e : ℤ) (ds : List ℤ) (k : ℕ) :
    shave (paint (k+1) p ds) e = paint k (shave p e) ds := by
  induction ds generalizing p k with
  | nil => rfl
  | cons d ds ih =>
    rw [paint,paint,show k+1+7 = k+7+1 by omega,ih]
    have eq : shave (digit p (k+1) d) e = digit (shave p e) k d := by
      funext j
      simp only [shave,digit,Nat.succ_le_succ_iff,Nat.add_sub_add_right]
      ring
    rw [eq]

theorem signed_paint (p : Jet) (rest : List ℤ) (hk : 8 ≤ k) :
    signed (paint k p rest) = signed p := by
  unfold signed
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [paint_early _ _ ((List.mem_range.mp hj).trans_le hk)]

theorem extend_idle (hi : i%7 ≠ 5) : (p,ds) ∈ extend i p ds := by
  simp [extend,hi]

theorem extend_hit (hi : i%7 = 5) (safe : ds.headD 0 < 0 → -1 ≤ d)
    (cap : 2*d.natAbs ≤ (p 8).natAbs + max (6+i) ((p 9).natAbs+3) + 5) :
    (digit p 8 d,d::ds) ∈ extend i p ds := by
  let b := ((p 8).natAbs + max (6+i) ((p 9).natAbs+3) + 5)/2
  have range : d.natAbs ≤ b := by unfold b; omega
  have ne : ¬(ds.headD 0 < 0 ∧ d < -1) := by omega
  simp only [extend,hi,bne_self_eq_false,Bool.false_eq_true,if_false,List.mem_filterMap]
  refine ⟨((d+b).toNat:ℤ),?_,?_⟩
  · change _ ∈ (List.range (2*b+1)).flatMap (fun j : ℕ => [(j:ℤ)])
    exact List.mem_flatMap.mpr ⟨(d+b).toNat,List.mem_range.mpr (by omega),by simp⟩
  have val : ((d+b).toNat:ℤ)-b = d := by omega
  change (if decide (ds.headD 0 < 0) && decide (((d+b).toNat:ℤ)-b < -1)
    then none else some (digit p 8 (((d+b).toNat:ℤ)-b), (((d+b).toNat:ℤ)-b)::ds)) = _
  rw [val]
  simp only [Bool.and_eq_true,decide_eq_true_eq,ne,if_false]

/-- A digit at place eight leaves place nine unchanged. -/
theorem extend_bound (par : digit p 8 d 0 = turn e)
    (val : (e+digit p 8 d 0*digit p 8 d 8).natAbs ≤ 5)
    (low : -(6:ℤ)-i ≤ e) (high : e ≤ ((digit p 8 d 9).natAbs:ℤ)+3) :
    2*d.natAbs ≤ (p 8).natAbs + max (6+i) ((p 9).natAbs+3) + 5 := by
  have ninth : digit p 8 d 9 = p 9 := by norm_num [digit,power]
  have eighth : digit p 8 d 8 = p 8 - 2*d := by norm_num [digit,power]; ring
  rw [ninth] at high
  rw [par,eighth] at val
  rcases turn_sign e with u|u <;> rw [u] at val <;>
    simp only [neg_mul,one_mul] at val <;> omega

end MatrixMortality.ReturnHinge
