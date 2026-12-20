import MatrixMortality.SpindleOrder
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # Two strictly positive integer matrices for the stack order -/

namespace MatrixMortality.Spindle

open scoped Matrix

/-- The two integer generators, in the basis of the endpoints of the real interval. -/
def letter : Bool → Matrix (Fin 2) (Fin 2) ℤ
  | false => !![10,12112;1514757,1502655]
  | true => !![69929785439866462345571673916908891597,
                509595380061686418501133608322183876322448;
               20192485102220619952014900274380879870842,
                91316612260033982044685310159662962653]

/-- The column for the line of coordinate x. -/
def column (x : ℚ) : Fin 2 → ℚ := ![x+1/125,2001/2000-x]

/-- Integer products, acting on rational columns. -/
def action (b : Bool) := (letter b).map (Int.cast : ℤ → ℚ)

/-- Any finite word may witness incidence, including the empty word. -/
def Reaches (x y : ℚ) : Prop :=
  ∃ (w : List Bool) (k : ℚ), k ≠ 0 ∧ (w.map action).prod *ᵥ column x = k • column y

theorem positive (b : Bool) : (∀ i j, 0 < letter b i j) ∧ (letter b).det ≠ 0 := by
  constructor
  · intro i j
    cases b <;> fin_cases i <;> fin_cases j <;> norm_num [letter]
  · cases b <;> norm_num [letter, Matrix.det_fin_two]

variable {x y z : ℚ} {o : Seed}

private theorem acts (b : Bool) (h : Inside x) :
    ∃ k : ℚ, k ≠ 0 ∧ action b *ᵥ column x = k • column (if b then turn x else tick x) := by
  cases b with
  | false =>
    refine ⟨1514767, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [action, letter, column, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, tick, v, u, d] <;> ring
  | true =>
    refine ⟨505804302767857917303653710019579666202125*(c*x+1),
      mul_ne_zero (by norm_num) (turn_den h).ne', ?_⟩
    have eq := turn_spec h
    ext i
    fin_cases i <;>
      norm_num [action, letter, column, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [mul_assoc, mul_add (c*x+1), mul_comm _ (turn x), eq]
      norm_num [a, c]
      ring
    · rw [mul_assoc, mul_sub (c*x+1), mul_comm _ (turn x), eq]
      norm_num [a, c]
      ring

private theorem unique {k l : ℚ} (hk : k ≠ 0) (h : k • column y = l • column z) : y = z := by
  have up := congrFun h 0
  have dn := congrFun h 1
  simp [column] at up dn
  have eq : k = l := by linear_combination 2000/2017 * up + 2000/2017 * dn
  subst l
  exact mul_left_cancel₀ hk (show k*y = k*z by linear_combination up)

private theorem extend (b : Bool) (h : Reaches x y) (hy : Inside y) :
    Reaches x (if b then turn y else tick y) := by
  obtain ⟨w,k,hk,hw⟩ := h
  obtain ⟨l,hl,g⟩ := acts b hy
  refine ⟨b::w,k*l,mul_ne_zero hk hl,?_⟩
  rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul,
    g, smul_smul]

private theorem realize (o : Seed) (w : List Bool) :
    ∃ (y k : ℚ), Hit o y ∧ k ≠ 0 ∧ (w.map action).prod *ᵥ column o.point = k • column y := by
  induction w with
  | nil => exact ⟨o.point,1,.start,one_ne_zero,by simp⟩
  | cons b w ih =>
    obtain ⟨t,k,ht,hk,hw⟩ := ih
    obtain ⟨l,hl,g⟩ := acts b ht.inside
    refine ⟨if b then turn t else tick t,k*l,?_,mul_ne_zero hk hl,?_⟩
    · cases b
      · exact ht.tick
      · exact ht.turn
    · rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul,
        g, smul_smul]

theorem reaches_iff (o : Seed) (y : ℚ) : Reaches o.point y ↔ Hit o y := by
  constructor
  · rintro ⟨w,k,hk,eq⟩
    obtain ⟨t,l,ht,_,g⟩ := realize o w
    exact (unique hk (eq.symm.trans g)).symm ▸ ht
  · intro h
    induction h with
    | start => exact ⟨[],1,one_ne_zero,by simp⟩
    | tick h ih => exact extend false ih h.inside
    | turn h ih => exact extend true ih h.inside

theorem stack_order (s t : List (ℕ × ℕ)) :
    Reaches (stack 0 s) (stack 0 t) ↔ Build s t :=
  (reaches_iff (seed s) _).trans (order s t)

theorem grid_order (i j n m : ℕ) :
    Reaches (v^(5*i+4)*q^(5*j+2)) (v^(5*n+4)*q^(5*m+2)) ↔ i ≤ n ∧ j ≤ m := by
  rw [← cell_point, ← cell_point, reaches_iff, grid]

end MatrixMortality.Spindle
