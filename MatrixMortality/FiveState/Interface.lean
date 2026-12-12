import MatrixMortality.FiveState.Kill
import MatrixMortality.FreeMonoidReturn

/-!
# A three-state interface with a rank-two cut

The data matrices are inverses, so their product reads the waits from left
to right. Intersecting with the cut plane gives the two-dimensional action.
-/

namespace MatrixMortality.FiveState

open scoped Matrix
open RationalBlock

/-- Inverse of the triangular matrix with top row (1,a,−H) and places t,σ. -/
def backward (a H t σ : ℚ) : Square (Fin 3) ℚ :=
  !![1, -a/t, H/σ; 0, 1/t, 0; 0, 0, 1/σ]

private theorem backward_mul (a H b K t σ u τ : ℚ)
    (ht : t ≠ 0) (hs : σ ≠ 0) (hu : u ≠ 0) (hr : τ ≠ 0) :
    backward a H t σ * backward b K u τ =
      backward (a+t*b) (H+σ*K) (t*u) (σ*τ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [backward, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp
  ring

namespace Radix

variable (c : Radix)

/-- The first coordinate vanishes on the cut plane. -/
def embed : Matrix (Fin 3) (Fin 2) ℚ :=
  !![0,0; -1/(c.D : ℚ),0; -1/(c.D : ℚ),-1]

/-- Plane coordinates after projection along (−1,1,1). -/
def view : Matrix (Fin 2) (Fin 3) ℚ :=
  !![-(c.D : ℚ), -(c.D : ℚ), 0; 0,1,-1]

/-- Projection followed by the inverse of the turn. -/
def read : Matrix (Fin 2) (Fin 3) ℚ := c.norm⁻¹ • (c.turn * c.view)

/-- The distinguished return, used only at wait zero. -/
def cut : Square (Fin 3) ℚ := c.embed * c.read

/-- Data action with a chosen head (the head is read by parity in the machine). -/
def stroke (body : List TagLetter) (n : ℕ) (h : TagLetter) :=
  backward (c.input [n]) (c.bill (output body h)) c.R (c.r^(output body h).length)

/-- Strictly positive waits are indexed from zero. -/
def data (body : List TagLetter) (n : ℕ) := c.stroke body (n+1) (head (n+1))

private theorem input_cons (n : ℕ) (w : List ℕ) :
    c.input (n::w) = c.input [n] + c.R * c.input w := by
  simp [input, charge, pow_succ]
  ring

private theorem bill_append (T U : List TagLetter) :
    c.bill (T ++ U) = c.bill T + c.r^T.length * c.bill U := by
  rw [bill, letters_append, List.length_append, pow_add, bill, bill]
  ring

private theorem data_word (body : List TagLetter) (w : List ℕ) :
    wordProduct (c.data body) w =
      backward (c.input (w.map Nat.succ)) (c.bill (stream body (w.map Nat.succ)))
        (c.R^w.length) (c.r^(stream body (w.map Nat.succ)).length) := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [backward, input, charge, bill, letters, value, stream]
  | cons n w ih =>
    have expand : stream body ((n+1)::w.map Nat.succ) =
        output body (head (n+1)) ++ stream body (w.map Nat.succ) := rfl
    rw [wordProduct_cons, ih, data, stroke, backward_mul _ _ _ _ _ _ _ _
      c.R_pos.ne' (pow_ne_zero _ c.r_pos.ne') (pow_ne_zero _ c.R_pos.ne')
      (pow_ne_zero _ c.r_pos.ne'), List.map_cons, expand, c.input_cons _ (w.map Nat.succ),
      c.bill_append,
      List.length_append, pow_add, List.length_cons, pow_succ']

private theorem crossing (a H t σ : ℚ) (ht : 0 < t) (hs : 0 < σ) :
    t • (c.view * backward a H t σ * c.embed) = c.passage a H (t/σ) := by
  have := c.dQ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [view, embed, backward, passage] <;>
    field_simp <;> ring

private theorem compressed (body : List TagLetter) (w : List ℕ) :
    (c.norm * c.R^w.length) • FreeMonoidReturn.returnMatrix (c.data body) c.embed c.read w =
      c.moves body w := by
  have calcPlane : c.action body (w.map Nat.succ) =
      (c.R^w.length) • (c.view * wordProduct (c.data body) w * c.embed) := by
    rw [data_word, c.crossing _ _ _ _ (pow_pos c.R_pos _) (pow_pos c.r_pos _)]
    simp only [action, List.length_map]
  rw [moves, calcPlane, FreeMonoidReturn.returnMatrix, read, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul, Matrix.mul_smul]
  rw [show c.norm * c.R^w.length * c.norm⁻¹ = c.R^w.length by
    have := c.norm_pos
    field_simp]
  simp only [Matrix.mul_assoc]

private theorem data_immortal (body : List TagLetter) : ¬IsMortal (c.data body) := by
  have fixed (n : ℕ) : c.data body n *ᵥ ![1,0,0] = ![1,0,0] := by
    funext i
    fin_cases i <;> simp [data, stroke, backward, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rintro ⟨w, _, zero⟩
  exact wordProduct_ne_zero_of_fixed _ _ fixed (by
    intro h
    have eqn := congrFun h 0
    norm_num at eqn) w zero

/-- Return family for the first compression. -/
def waits (body : List TagLetter) : ℕ → Square (Fin 3) ℚ
  | 0 => c.cut
  | n+1 => c.data body n

theorem waits_iff (body : List TagLetter) :
    IsMortal (c.waits body) ↔ IsMortal (c.moves body) := by
  let e : ℕ ≃ ℕ ⊕ Unit := natEquivOption.trans (Equiv.optionEquivSumPUnit _)
  have labels :
      InterfaceCompression.generator (c.data body) (fun _ : Unit => c.embed)
        (fun _ : Unit => c.read) ∘ e = c.waits body := by
    funext n
    cases n <;> rfl
  rw [← labels, isMortal_comp_equiv, FreeMonoidReturn.physical_isMortal_iff_returnFamily,
    or_iff_right (c.data_immortal body), ← funext (c.compressed body)]
  exact (isMortal_smulMatrix_iff (fun w : List ℕ => c.norm * c.R^w.length) (fun w =>
    mul_ne_zero c.norm_pos.ne' (pow_ne_zero w.length c.R_pos.ne')) _).symm

end Radix
end MatrixMortality.FiveState
