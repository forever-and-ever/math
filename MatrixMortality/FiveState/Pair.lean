import MatrixMortality.FiveState.Interface
import MatrixMortality.SingularReturnFamily

/-!
# Five coordinates suffice

The zero wait differs from the extrapolated even return on just one
coordinate. The fifth state carries that correction. After one pulse only
the ordinary four-state unary clock and parity switch remain.
-/

namespace MatrixMortality.FiveState.Radix

open scoped Matrix
open RationalBlock

variable (c : Radix)

private def forward : Square (Fin 3) ℚ :=
  !![1, c.input [0], -c.bill [.b]; 0, c.R, 0; 0, 0, c.r]

private def extrapolate := backward (c.input [0]) (c.bill [.b]) c.R c.r

private theorem forward_inv : c.forward * c.extrapolate = 1 := by
  have := c.r_pos
  have hR := c.R_pos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forward, extrapolate, backward] <;> field_simp <;> ring

private theorem forward_turn : c.view * c.forward * c.embed = c.turn := by
  have hs := c.sQ
  have hd := c.dQ
  have hdv := c.D_cast
  have ratio_eq : 1 - c.ratio = c.D / (c.s : ℚ) := by
    rw [ratio, hdv]
    field_simp
  have balance : c.input [0] - c.bill [.b] = -(c.R + c.r) := by
    simp [input, bill, charge, letters, value, bit]
    rw [c.R_ratio, c.B_cast, ratio]
    field_simp
    rw [hdv]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [view, forward, embed, turn]
  · field_simp
    linear_combination balance
  · simp [bill, letters, value, bit]
    field_simp
    ring
  · rw [c.R_ratio]
    field_simp
    have e := (eq_div_iff hs.ne').mp ratio_eq
    linear_combination c.r * e

private theorem fixes_plane : c.cut * c.forward * c.embed = c.embed := by
  have pos := c.norm_pos
  rw [cut, read, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc c.view, c.forward_turn, c.turn_sq, Matrix.mul_smul, Matrix.mul_one,
    inv_smul_smul₀ pos.ne']

/-- Transient output column. -/
def correction (i : Fin 3) : ℚ := c.cut i 0 - if i = 0 then 1 else 0

private theorem rank_one :
    c.extrapolate + Matrix.vecMulVec c.correction (c.extrapolate 0) = c.cut := by
  let A := c.cut * c.forward
  have zero (i : Fin 3) : A i 0 = c.cut i 0 := by
    simp [A, forward, Matrix.mul_apply, Fin.sum_univ_succ]
  have col (i : Fin 3) (j : Fin 2) : (A * c.embed) i j = c.embed i j :=
    congrFun (congrFun c.fixes_plane i) j
  have two (i : Fin 3) : A i 2 = if i = 2 then 1 else 0 := by
    have test := col i 1
    simp [Matrix.mul_apply, Fin.sum_univ_succ, embed] at test
    fin_cases i <;> simpa using test
  have one (i : Fin 3) : A i 1 = if i = 1 then 1 else 0 := by
    have test := col i 0
    have := c.dQ
    simp [Matrix.mul_apply, Fin.sum_univ_succ, embed, two] at test
    fin_cases i
    · simpa [c.D_pos.ne'] using test
    · exact mul_right_cancel₀ (show -1/(c.D : ℚ) ≠ 0 by simp [c.D_pos.ne'])
        (by simpa using test)
    · simpa [c.D_pos.ne'] using test
  have overwrite : A = 1 + Matrix.vecMulVec c.correction ![1,0,0] := by
    ext i j
    fin_cases j <;> simp [zero, one, two, Matrix.one_apply, Matrix.vecMulVec, correction]
  have recover : A * c.extrapolate = c.cut := by
    rw [show A = c.cut * c.forward from rfl, Matrix.mul_assoc, c.forward_inv, Matrix.mul_one]
  have row : ![1,0,0] ᵥ* c.extrapolate = c.extrapolate 0 := by
    funext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  rwa [overwrite, Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul, row] at recover

/-- Discrepancy increment per tick of the inverse data clock. -/
def pulse : ℚ := -1 / (c.s * c.R : ℚ)

/-- Fixed generator: pulse, swap the output channels, discard the transient. -/
def clock : Square (Fin 5) ℚ := !![
  1,c.pulse,0,0,0; 0,1,0,0,0; 0,0,0,1,0; 0,0,1,0,0; 0,0,0,0,0]

/-- Injection into the even channel with one transient row. -/
def load : Matrix (Fin 5) (Fin 3) ℚ := !![
  1,0,0; 0,1,0; 0,0,1; 0,0,0; 1,-c.input [0]/c.R,c.bill [.b]/c.r]

/-- Only the odd channel (column three) depends on the source body. -/
def unload (body : List TagLetter) : Matrix (Fin 3) (Fin 5) ℚ :=
  let T := output body .c
  let σ := c.r^T.length
  !![1, -c.input [0]/c.R, c.bill [.b]/c.r, c.bill T/σ, c.correction 0;
     0, 1/c.R, 0, 0, c.correction 1;
     0, 0, 1/c.r, 1/σ, c.correction 2]

/-- The two physical generators. -/
def pair (body : List TagLetter) := ReturnFamily.pairGenerator c.clock (c.load * c.unload body)

private theorem zero_wait (body : List TagLetter) :
    ReturnFamily.returnMatrix c.clock c.load (c.unload body) 0 = c.cut := by
  rw [← rank_one, ReturnFamily.returnMatrix, pow_zero, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unload, load, extrapolate, backward, Matrix.vecMulVec,
      Matrix.mul_apply, Fin.sum_univ_succ]

private def live (n : ℕ) : Matrix (Fin 5) (Fin 3) ℚ :=
  !![1,n*c.pulse,0; 0,1,0; 0,0,if n%2=0 then 1 else 0;
     0,0,if n%2=0 then 0 else 1; 0,0,0]

private theorem next_live (n : ℕ) : c.clock * c.live n = c.live (n+1) := by
  have flip : (n+1)%2 = 0 ↔ ¬ n%2 = 0 := by omega
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clock, live, Matrix.mul_apply, Fin.sum_univ_succ, flip, add_mul] <;>
    split_ifs <;> first | rfl | omega

private theorem pulse_train (n : ℕ) : c.clock^(n+1) * c.load = c.live (n+1) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [clock, load, live, Matrix.mul_apply, Fin.sum_univ_succ]
  | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, next_live]

private theorem elapsed (body : List TagLetter) (n : ℕ) :
    c.unload body * c.live n = c.stroke body n (head n) := by
  have amount : n*c.pulse + -c.input [0]/c.R = -c.input [n]/c.R := by
    simp [input, charge, pulse]
    ring
  by_cases even : n%2 = 0
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unload, live, stroke, backward, head, even, Matrix.mul_apply, Fin.sum_univ_succ,
        amount, output, nearyBody]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unload, live, stroke, backward, head, even, Matrix.mul_apply, Fin.sum_univ_succ, amount]

theorem pair_iff (body : List TagLetter) : IsMortal (c.pair body) ↔ IsMortal (c.moves body) := by
  have pure (n : ℕ) : c.clock^n ≠ 0 := by
    cases n with
    | zero => simp
    | succ n =>
      intro hz
      have test := congrFun (congrFun (c.pulse_train n) 0) 0
      simp [hz, live] at test
  have family : ReturnFamily.returnMatrix c.clock c.load (c.unload body) =
      c.waits body := by
    funext n
    cases n with
    | zero => exact c.zero_wait body
    | succ n =>
      rw [ReturnFamily.returnMatrix, Matrix.mul_assoc, c.pulse_train, c.elapsed]
      rfl
  rw [pair, ReturnFamily.pairGenerator_isMortal_iff_returnFamily _ _ _ pure,
    family, c.waits_iff]

end MatrixMortality.FiveState.Radix
