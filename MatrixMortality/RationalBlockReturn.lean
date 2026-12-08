import MatrixMortality.RationalBlockMatrices
import MatrixMortality.SingularReturnFamily

/-!
# Six-state binary realization by replacing the zeroth wait

All positive waits already have a four-state realization. Normalizing the
rank-one separator kills one column of its difference from the zeroth data
return; two extra transient coordinates implement exactly this difference.
-/

namespace MatrixMortality.RationalBlock

open scoped Matrix

namespace Weights

variable {R : Type*} [FractionArithmetic R]

/-- Coordinates of the preimage of the initial column under the unmodified
zeroth return. Its middle coordinate is the reciprocal of the stride. -/
def preY (w : Weights R) := w.initialPlace / w.place .b

/-- Discrepancy coordinate of the preimage of the initial column. -/
def preD (w : Weights R) := w.initialDebt - w.debt .b * w.preY

/-- The terminal row on that preimage; nonzero throughout the source. -/
def normalizer (w : Weights R) := w.preD + w.stop / w.stride - w.stop * w.preY

/-- Four live unary coordinates and two coordinates forgotten after one step. -/
def ambient : Square (Fin 6) R := !![
  1, 1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]

/-- Inject the three interface registers and record two correction coordinates. -/
def load (w : Weights R) : Matrix (Fin 6) (Fin 3) R := !![
  1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0; 1, -(w.stride * w.preD), 0; 0, -(w.stride * w.preY), 1]

/-- Commit the live registers and apply the rank-two zeroth-wait correction. -/
def unload (w : Weights R) : Matrix (Fin 3) (Fin 6) R :=
  let x := 1 / w.normalizer
  let h := w.initialDebt * x
  let y := w.initialPlace * x
  !![1, 0, w.debt .b, w.debt .c, h-1, -(w.stop*h) - w.debt .b;
     0, w.stride, 0, 0, x, -(w.stop*x);
     0, 0, w.place .b, w.place .c, y, -(w.stop*y) - w.place .b]

/-- Expand the inner dimension three so the same chart evaluates in effective fractions. -/
def physical (w : Weights R) : Option Unit → Square (Fin 6) R
  | some _ => ambient
  | none => fun i j =>
      w.load i 0 * w.unload 0 j + w.load i 1 * w.unload 1 j + w.load i 2 * w.unload 2 j

end Weights

private theorem regular (b : ℕ) (initial body : List TagLetter) (large : 2 ≤ b) :
    0 < (weights b initial body).normalizer := by
  let r := radix b
  have rpos := radix_pos b
  have half : (1 : ℚ) / 2 < r := by
    have qpos : (0 : ℚ) < den b := by exact_mod_cast den_pos b
    have eqn : (den b : ℚ) + 1 = 2 * num b := by exact_mod_cast den_eq b
    exact (lt_div_iff₀ qpos).2 (by linarith)
  have upper := radix_bound b
  have unit : radix b ≤ 1 := by linarith
  have power_le : radix b ^ initial.length ≤ 1 := pow_le_one₀ rpos.le unit
  have pre_le : radix b ^ initial.length / radix b ≤ 2 := (div_le_iff₀ rpos).2 (by
    change (1 : ℚ) / 2 < radix b at half
    linarith)
  have place_pos : 0 < base b := pow_pos rpos _
  have place_le : base b ≤ 1/3 := calc
    base b ≤ radix b ^ 3 := pow_le_pow_of_le_one rpos.le unit (by omega)
    _ ≤ (2/3 : ℚ) ^ 3 := pow_le_pow_left₀ rpos.le upper 3
    _ ≤ _ := by norm_num
  have reserve : (24 : ℚ) ≤ 8 / base b := (le_div_iff₀ place_pos).2 (by linarith)
  have init_le : letterValue b initial ≤ 8 := by
    clear pre_le power_le
    induction initial with
    | nil => norm_num [letterValue, value]
    | cons a t ih =>
      change (digit a : ℚ) + radix b * letterValue b t ≤ 8
      have hd : (digit a : ℚ) ≤ 2 := by cases a <;> norm_num [digit]
      nlinarith [mul_le_mul_of_nonneg_left ih rpos.le]
  have norm : (weights b initial body).normalizer =
      scale b * (-letterValue b initial + 8/base b - 6*(radix b ^ initial.length / radix b)) := by
    simp [Weights.normalizer, Weights.preD, Weights.preY, weights, marker, output,
      nearyBody, letterValue, value, digit]
    ring
  rw [norm]
  exact mul_pos (by exact_mod_cast pow_pos (den_pos b) b) (by linarith)

private def live (n : ℕ) : Matrix (Fin 6) (Fin 3) ℚ := !![
  1, n, 0; 0, 1, 0; 0, 0, if n % 2 = 0 then 1 else 0;
  0, 0, if n % 2 = 0 then 0 else 1; 0, 0, 0; 0, 0, 0]

private theorem first_wait (w : Weights ℚ) : Weights.ambient * w.load = live 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Weights.ambient, Weights.load, live, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem next_wait (n : ℕ) : Weights.ambient * live n = live (n+1) := by
  by_cases e : n % 2 = 0
  · have ne : (n+1) % 2 ≠ 0 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Weights.ambient, live, e, ne, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]
  · have ne : (n+1) % 2 = 0 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Weights.ambient, live, e, ne, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]

private theorem load_wait (w : Weights ℚ) (n : ℕ) :
    Weights.ambient ^ (n+1) * w.load = live (n+1) := by
  induction n with
  | zero => simpa using first_wait w
  | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, next_wait]

private theorem positive_return (w : Weights ℚ) (n : ℕ) :
    ReturnFamily.returnMatrix Weights.ambient w.load w.unload (n+1) =
      w.commit ((n+1 : ℕ) : ℚ) (head (n+1)) := by
  rw [ReturnFamily.returnMatrix, Matrix.mul_assoc, load_wait]
  by_cases e : (n+1) % 2 = 0 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [live, Weights.unload, Weights.commit, head, e, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem zero_return (w : Weights ℚ) (step_ne : w.stride ≠ 0)
    (place_ne : w.place .b ≠ 0) (norm_ne : w.normalizer ≠ 0) :
    ReturnFamily.returnMatrix Weights.ambient w.load w.unload 0 =
      (1/w.normalizer) • Matrix.vecMulVec w.start₃ w.read₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ReturnFamily.returnMatrix, Weights.load, Weights.unload, Weights.start₃, Weights.read₃,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec] <;>
    field_simp [norm_ne] <;>
    simp only [Weights.normalizer, Weights.preD, Weights.preY] <;>
    field_simp [step_ne, place_ne] <;> ring

private def data (w : Weights ℚ) (n : ℕ) := w.commit ((n+1 : ℕ) : ℚ) (head (n+1))

private theorem all_data (b : ℕ) (initial body : List TagLetter) (word : List ℕ) :
    wordProduct (data (weights b initial body)) word *ᵥ (weights b initial body).start₃ =
      state b initial body (word.reverse.map (·+1)) 0 := by
  induction word with
  | nil => simp [state_start]
  | cons n w ih =>
    rw [wordProduct_cons, ← Matrix.mulVec_mulVec, ih]
    simpa [data, List.reverse_cons] using commit_state b initial body
      (w.reverse.map (·+1)) 0 (n+1)

private theorem data_mortal_iff (b : ℕ) (initial body : List TagLetter) :
    let w := weights b initial body
    IsMortal (separatedGenerator (Matrix.vecMulVec w.start₃ w.read₃) (data w)) ↔
      Match (b+1) initial body := by
  dsimp only
  rw [mortal_adjoin_outer_iff]
  constructor
  · rintro ⟨word, hz⟩
    rw [bridgeScalar, all_data] at hz
    exact decode ((state_read ..).mp hz)
  · intro m
    obtain ⟨g, positive, accepts⟩ := encode m
    refine ⟨(g.map (·-1)).reverse, ?_⟩
    rw [bridgeScalar, all_data, List.reverse_reverse, List.map_map]
    have restore : g.map ((·+1) ∘ (·-1)) = g := by
      calc
        _ = g.map id := List.map_congr_left fun n hn => by
          have := positive n hn
          change n-1+1 = n
          omega
        _ = g := List.map_id g
    rw [restore]
    exact (state_read ..).mpr accepts

private def count : Option ℕ ≃ ℕ where
  toFun | none => 0 | some n => n+1
  invFun | 0 => none | n+1 => some n
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

theorem physical_mortal_iff_match (b : ℕ) (initial body : List TagLetter) (large : 2 ≤ b) :
    IsMortal (weights b initial body).physical ↔ Match (b+1) initial body := by
  let w := weights b initial body
  have ne : w.normalizer ≠ 0 := (regular b initial body large).ne'
  have stride : w.stride ≠ 0 := (pow_pos (radix_pos b) _).ne'
  have place : w.place .b ≠ 0 := (pow_pos (radix_pos b) _).ne'
  have cut : w.physical = ReturnFamily.pairGenerator Weights.ambient (w.load * w.unload) := by
    funext l
    cases l with
    | some _ => rfl
    | none =>
      ext i j
      simp [Weights.physical, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]
  have immortal (n : ℕ) : (Weights.ambient : Square (Fin 6) ℚ) ^ n ≠ 0 := by
    cases n with
    | zero => simp
    | succ n =>
      intro hz
      have run := congr_fun (congr_fun (load_wait w n) 0) 0
      simp [hz, live] at run
  let f := separatedGenerator (Matrix.vecMulVec w.start₃ w.read₃) (data w)
  let scal : Option ℕ → ℚ := fun l => if l.isNone then 1/w.normalizer else 1
  have same : ReturnFamily.returnMatrix Weights.ambient w.load w.unload ∘ count =
      fun l => scal l • f l := by
    funext l
    cases l with
    | none => exact zero_return w stride place ne
    | some n => simpa [scal, f, count, separatedGenerator, data] using positive_return w n
  change IsMortal w.physical ↔ _
  rw [cut, ReturnFamily.pairGenerator_isMortal_iff_returnFamily _ _ _ immortal,
    ← isMortal_comp_equiv _ count, same, isMortal_smulMatrix_iff scal (by
      intro l; cases l <;> simp [scal, ne])]
  exact data_mortal_iff b initial body

end MatrixMortality.RationalBlock
