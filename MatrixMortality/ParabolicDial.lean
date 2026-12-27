import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Returns of a parabolic and a shifted reciprocal

The word order is matrix order. Once the first reciprocal has been
removed, the initial translations leave an integer. A congruence on
its denominator holds before any cancellation.
-/

namespace MatrixMortality.ParabolicDial

/-- The reversing letter. -/
def turn (p : ℕ) (x : ℚ) : ℚ :=
  ((p : ℚ) + 1) * (2*p + 1) / (p + 1 + p*x)

/-- Evaluate on the line 1. The false letter adds one. -/
def read (p : ℕ) : List Bool → ℚ
  | [] => 1
  | false :: w => read p w + 1
  | true :: w => turn p (read p w)

/-- One reciprocal followed by a possibly empty string of translations. -/
def digit (k : ℕ) : List Bool := true :: List.replicate k false

/-- All concatenations of the two proposed returns. -/
inductive Home (p : ℕ) : List Bool → Prop where
  | stop : Home p []
  | short {w} : Home p w → Home p (digit (2*p+1) ++ w)
  | long {w} : Home p w → Home p (digit (p+1) ++ true :: w)

variable {p : ℕ} {w : List Bool} {x : ℚ}

private theorem positive (p : ℕ) (w : List Bool) : 0 < read p w := by
  induction w with
  | nil => exact zero_lt_one
  | cons b u ih =>
    cases b with
    | false => exact add_pos ih zero_lt_one
    | true =>
      change 0 < turn p (read p u)
      unfold turn
      positivity

private theorem peak (hp : 2 ≤ p) (hx : 0 < x) : turn p x < 2 * (p : ℚ) + 1 := by
  have hp' : 0 < (p : ℚ) := by positivity
  refine (div_lt_iff₀ (by positivity : 0 < (p : ℚ)+1+p*x)).2 ?_
  rw [mul_comm ((p : ℚ)+1)]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (mul_pos hp' hx)) (by positivity)

private theorem first (hp : 2 ≤ p) (hx : 0 < x) :
    turn p x = 1 ↔ x = 2 * (p : ℚ) + 2 := by
  have hp' : 0 < (p : ℚ) := by positivity
  rw [turn, div_eq_iff (by positivity)]
  constructor
  · intro h
    refine mul_left_cancel₀ hp'.ne' ?_
    linear_combination -h
  · rintro rfl
    ring

private theorem second (hp : 2 ≤ p) (hx : 0 < x) :
    turn p x = p + 1 ↔ x = 1 := by
  have hp' : 0 < (p : ℚ) := by positivity
  rw [turn, div_eq_iff (by positivity)]
  constructor
  · intro h
    refine mul_left_cancel₀ (by positivity : ((p : ℚ)+1)*p ≠ 0) ?_
    linear_combination -h
  · rintro rfl
    ring

private theorem column (p : ℕ) (w : List Bool) :
    ∃ a b : ℕ, 0 < b ∧ b ≡ 1 [MOD p] ∧ read p w = (a : ℚ) / b := by
  induction w with
  | nil => exact ⟨1, 1, Nat.one_pos, Nat.ModEq.refl _, by norm_num [read]⟩
  | cons k u ih =>
    obtain ⟨a, b, hb, r, e⟩ := ih
    cases k with
    | false =>
      refine ⟨a+b, b, hb, r, ?_⟩
      rw [read, e, Nat.cast_add]
      field_simp
    | true =>
      refine ⟨(p+1)*(2*p+1)*b, (p+1)*b+p*a, by positivity, ?_, ?_⟩
      · have z : p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (dvd_refl _)
        simpa using ((z.add (Nat.ModEq.refl 1)).mul r).add (z.mul (Nat.ModEq.refl a))
      · rw [read, turn, e]
        push_cast
        field_simp

private theorem tag (p j : ℕ) (w : List Bool) (h : turn p (read p w) = j) :
    j ≡ 1 [MOD p] := by
  obtain ⟨a, b, hb, r, e⟩ := column p w
  have eq : j*((p+1)*b+p*a) = (p+1)*(2*p+1)*b := by
    have ham : turn p ((a : ℚ)/b) = (j : ℚ) := e ▸ h
    have rat :
        (j : ℚ)*((p+1)*b+p*a) = (p+1)*(2*p+1)*b := by
      have solve := (div_eq_iff (by positivity : (p : ℚ)+1+p*((a : ℚ)/b) ≠ 0)).mp ham
      rw [solve]
      field_simp
    exact_mod_cast rat
  have z : p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (dvd_refl _)
  have t := z.add (Nat.ModEq.refl 1)
  have lo : (p+1)*b+p*a ≡ 1 [MOD p] := by
    simpa using (t.mul r).add (z.mul (Nat.ModEq.refl a))
  have hi : (p+1)*(2*p+1)*b ≡ 1 [MOD p] := by
    simpa using (t.mul ((Nat.ModEq.refl 2 |>.mul z).add (Nat.ModEq.refl 1))).mul r
  calc
    j ≡ j*((p+1)*b+p*a) [MOD p] := by simpa using (Nat.ModEq.refl j).mul lo.symm
    _ = (p+1)*(2*p+1)*b := eq
    _ ≡ 1 [MOD p] := hi

private theorem two_values (hp : 2 ≤ p) (j : ℕ) (u : List Bool)
    (e : turn p (read p u) = j) : j = 1 ∨ j = p+1 := by
  have hj : j < 2*p+1 := by exact_mod_cast (e ▸ peak hp (positive p u) :
    (j : ℚ) < 2*p+1)
  have hj' : 0 < j := by
    have pos : 0 < turn p (read p u) := positive p (true :: u)
    exact_mod_cast (e ▸ pos : 0 < (j : ℚ))
  have r := tag p j u e
  have top : p+1 ≡ 1 [MOD p] := by
    simp [Nat.ModEq]
  have small := (r.trans top.symm).le_of_lt_add (by omega)
  by_cases h : j < 1+p
  · have := r.le_of_lt_add h
    exact .inl (by omega)
  · exact .inr (by omega)

private theorem translate (p k : ℕ) (u : List Bool) :
    read p (List.replicate k false ++ u) = read p u + k := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, read, ih, Nat.cast_succ, add_assoc]

private theorem split (w : List Bool) :
    ∃ (k : ℕ) (u : List Bool), w = List.replicate k false ++ u ∧
      (u = [] ∨ ∃ v, u = true :: v) := by
  induction w with
  | nil => exact ⟨0, [], rfl, .inl rfl⟩
  | cons b u ih =>
    cases b with
    | true => exact ⟨0, true :: u, rfl, .inr ⟨u, rfl⟩⟩
    | false =>
      obtain ⟨k, v, h, a⟩ := ih
      exact ⟨k+1, v, by rw [List.replicate_succ, List.cons_append, h], a⟩

private theorem parse (hp : 2 ≤ p) (n : ℕ) (h : w.length = n) (e : read p w = 1) :
    Home p w := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => exact .stop
    | cons b u =>
      cases b with
      | false =>
        have never : 1 < read p (false :: u) := lt_add_of_pos_left _ (positive p u)
        exact False.elim (never.ne' e)
      | true =>
        have goal := (first hp (positive p u)).mp e
        obtain ⟨k, v, rfl, cut⟩ := split u
        have val := (translate p k v).symm.trans goal
        have bound : k < 2*p+2 := by
          have lt : (k : ℚ) < 2*p+2 := val ▸ lt_add_of_pos_left _ (positive p v)
          exact_mod_cast lt
        have exactNat : read p v = ↑(2*p+2-k) := by
          rw [Nat.cast_sub bound.le]
          push_cast
          linarith
        rcases cut with rfl | ⟨l, rfl⟩
        · have done : (1 : ℕ) = 2*p+2-k := by
            exact_mod_cast (show (1 : ℚ) = ↑(2*p+2-k) from exactNat)
          have size : k = 2*p+1 := by omega
          rw [size]
          exact Home.short Home.stop
        · have len : k + l.length + 2 = n := by simpa [add_comm, add_assoc, add_left_comm] using h
          rcases two_values hp _ l exactNat with left | right
          · have size : k = 2*p+1 := by omega
            have hit : read p (true :: l) = 1 := by rw [exactNat, left, Nat.cast_one]
            have small : (true :: l).length < n := by
              rw [List.length_cons]
              omega
            have tail := ih _ small rfl hit
            rw [size]
            exact Home.short tail
          · have size : k = p+1 := by omega
            have hit : read p l = 1 := (second hp (positive p l)).mp
              (by simpa [read, right] using exactNat)
            rw [size]
            exact Home.long (ih _ (by omega : l.length < n) rfl hit)

/-- No word outside the two-block language returns to the source. -/
theorem returns (hp : 2 ≤ p) (w : List Bool) : read p w = 1 ↔ Home p w := by
  refine ⟨parse hp _ rfl, ?_⟩
  intro h
  induction h with
  | stop => rfl
  | short h ih =>
    rw [digit, List.cons_append, read, first hp (positive _ _), translate, ih]
    push_cast
    ring
  | long h ih =>
    rw [digit, List.cons_append, read, first hp (positive _ _), translate, read,
      (second hp (positive _ _)).mpr ih]
    push_cast
    ring

end MatrixMortality.ParabolicDial
