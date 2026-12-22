import MatrixMortality.PeakWord

/-! # The only word can have an exponentially higher middle -/

namespace MatrixMortality.Peak
open PrimitiveResidue
open scoped Matrix

/-- The open positive cone, before normalizing the column. -/
def Bright (v : Column) := ∀ i, 0 < v i

private theorem positive (a : Bool) : ∀ i j, 0 < letter a i j := by
  intro i j
  cases a <;> fin_cases i <;> fin_cases j <;> decide

private theorem forward (a : Bool) {z : Column} (h : Bright ((letter a).adjugate *ᵥ z)) :
    Bright z := by
  let x := (letter a).adjugate *ᵥ z
  intro i
  have grows : 0 < (letter a *ᵥ x) i := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact add_pos (mul_pos (positive a i 0) (h 0)) (mul_pos (positive a i 1) (h 1))
  rw [show letter a *ᵥ x = _ from cancel_step a z, Pi.smul_apply, smul_eq_mul] at grows
  exact (mul_pos_iff_of_pos_left (by decide : (0 : ℤ) < 7)).mp grows

private theorem transmit (w : List Bool) {z : Column} (h : Bright (pull w z)) : Bright z := by
  induction w with
  | nil => exact h
  | cons a w ih => exact ih (forward a h)

private theorem reduce {x : Column} (h : Ray 1 x) : Ray 1 (trim x) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have row (i) : (content x : ZMod 7) * (trim x i : ZMod 7) = (x i : ZMod 7) := by
    have eq : (content x : ℤ) * trim x i = x i := congrFun (trim_spec x) i
    exact_mod_cast congrArg (fun n : ℤ => (n : ZMod 7)) eq
  have nz := (row 1).trans_ne h.1
  refine ⟨right_ne_zero_of_mul nz,mul_left_cancel₀ (left_ne_zero_of_mul nz) ?_⟩
  rw [row, one_mul, row, h.2, one_mul]

/-- One can force an arbitrary word while keeping the whole orbit positive. -/
theorem aim (w : List Bool) : ∃ z, Primitive z ∧ Ray 1 z ∧ Bright (pull w z) := by
  let e : Column := ![1,1]
  let k : ℤ := 7 * (height (pull w e) + 1 : ℕ)
  let q := k • push w e + e
  have unit (i) : (q i : ZMod 7) = 1 := by
    have ei : e i = 1 := by fin_cases i <;> rfl
    simp [q, k, ei, show (7 : ZMod 7) = 0 by decide]
  have raw : Ray 1 q := ⟨by rw [unit]; decide, by rw [unit, unit, one_mul]⟩
  have nz : q ≠ 0 := fun zero => raw.1 (by simp [zero])
  refine ⟨trim q,trim_primitive nz,reduce raw,fun i => ?_⟩
  have cost : -(pull w e i) < k := by
    have bound : (pull w e i).natAbs ≤ height (pull w e) := by
      fin_cases i <;> simp [height]
    unfold k
    omega
  have pos : 0 < pull w q i := by
    have ei : e i = 1 := by fin_cases i <;> rfl
    have step : k ≤ k * 7^w.length :=
      le_mul_of_one_le_right (by unfold k; positivity) (one_le_pow₀ (by decide))
    rw [show q = k • push w e + e from rfl, pull_add, pull_scale, pull_push, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ei, mul_one]
    exact neg_lt_iff_pos_add.mp (cost.trans_le step)
  have scale := congrFun ((pull_scale w (content q) (trim q)).symm.trans
    (congrArg (pull w) (trim_spec q))) i
  have gain : 0 < (content q : ℤ) * pull w (trim q) i := lt_of_lt_of_eq pos scale.symm
  exact (mul_pos_iff_of_pos_left (Int.natCast_pos.mpr (content_pos nz))).mp gain

private theorem step_cost (a : Bool) (z : Column) :
    height (letter a *ᵥ ((letter a).adjugate *ᵥ z)) = 7 * height z := by
  rw [cancel_step]
  simp [height, Int.natAbs_mul, mul_add]

private theorem rise (z : Column) (n : ℕ) (lit : Bright (pull (List.replicate n true) z)) :
    9^n * height (pull (List.replicate n true) z) ≤ 7^n * height z := by
  induction n with
  | zero => simp [pull]
  | succ n ih =>
    let y := pull (List.replicate n true) z
    let x := (letter true).adjugate *ᵥ y
    have good : Bright x := lit
    have gain : 9 * height x ≤ 7 * height y := by
      rw [← step_cost true y]
      exact lower (fun i j => (positive true i j).le) (fun i => (good i).le)
    change 9^(n+1) * height x ≤ _
    calc
      _ = 9^n * (9 * height x) := by rw [pow_succ, mul_assoc]
      _ ≤ 9^n * (7 * height y) := Nat.mul_le_mul_left _ gain
      _ = 7 * (9^n * height y) := mul_left_comm ..
      _ ≤ 7 * (7^n * height z) := Nat.mul_le_mul_left _ (ih (forward true good))
      _ = _ := by rw [pow_succ', mul_assoc]

private theorem fall (z : Column) (n : ℕ) :
    9^n * height z ≤ 7^n * height (pull (List.replicate n false) z) := by
  induction n with
  | zero => simp [pull]
  | succ n ih =>
    let y := pull (List.replicate n false) z
    let x := (letter false).adjugate *ᵥ y
    have drop : 7 * height y ≤ 5 * height x := by
      rw [← step_cost false y]
      exact upper (letter false) x
    have loss : 9 * height y ≤ 7 * height x := by omega
    change _ ≤ 7^(n+1) * height x
    calc
      _ = 9 * (9^n * height z) := by rw [pow_succ', mul_assoc]
      _ ≤ 9 * (7^n * height y) := Nat.mul_le_mul_left _ ih
      _ = 7^n * (9 * height y) := mul_left_comm ..
      _ ≤ 7^n * (7 * height x) := Nat.mul_le_mul_left _ loss
      _ = _ := by rw [pow_succ, mul_assoc]

/-- The unique unrestricted hit has two runs of length n. The middle
height exceeds both endpoint heights by a factor of at least (9/7)ⁿ. -/
theorem excursion (n : ℕ) :
    let u := List.replicate n true
    let v := List.replicate n false
    ∃ x y z, Primitive x ∧ Primitive y ∧ Primitive z ∧ Bright x ∧ Bright y ∧ Bright z ∧
      Hit x y u ∧ Hit y z v ∧ (∀ w, Hit x z w ↔ w = u ++ v) ∧
      9^n * max (height x) (height z) ≤ 7^n * height y := by
  intro u v
  obtain ⟨z,p,h,lit⟩ := aim (u ++ v)
  have mid := pull_append u v z
  have light : Bright (pull u (pull v z)) := mid ▸ lit
  have glow := transmit u light
  refine ⟨pull (u ++ v) z,pull v z,z,primitive p h _,primitive p h _,p,lit,glow,
    transmit v glow,by rw [mid]; exact hit ..,hit ..,fun w => ?_,?_⟩
  · exact ⟨forced h, fun eq => eq.symm ▸ hit _ z⟩
  · rw [mid, ← Nat.mul_max_mul_left]
    exact max_le (rise _ n light) (fall z n)

end MatrixMortality.Peak
