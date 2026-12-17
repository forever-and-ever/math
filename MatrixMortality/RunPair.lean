import MatrixMortality.RunSpeed

/-!
# Two positive-cone maps and a register with every transition
-/

namespace MatrixMortality.RunBarrier

open Polynomial
open scoped Matrix Polynomial

noncomputable section

namespace Pair

/-- The two nonsingular letters, acting on columns. -/
def letter : Bool → Plate ℤ
  | false => !![0, 8; 1, 2]
  | true => !![1, 8; 1, 0]

/-- Product in display order; the rightmost factor acts first. -/
def spell (w : List Bool) : Plate ℤ := (w.map letter).prod

theorem spell_append (w v : List Bool) : spell (w ++ v) = spell w * spell v := by
  simp [spell]

/-- The affine map x ↦ 9−8x in the register coordinate. -/
def blank : List Bool := [false,true,true,false,true]

/-- After a delay this word lowers the register index by one. -/
def back : List Bool := [false,true,true,true,false]

private def burst : List Bool := [true,true,false,true]
private def beat : List Bool := [false,true,false,true]

/-- After a delay this word raises the register index by two. -/
def leap : List Bool :=
  burst ++ (beat ++ (beat ++ (beat ++ (burst ++
    ([true,false,true,true] ++ [false,true,true,true])))))

theorem blank_eq : spell blank = !![256, 512; 160, 192] := by decide

theorem back_eq : spell back = !![64, 704; 88, 456] := by decide

theorem leap_eq : spell leap = (2^41 : ℤ) • !![54, 100; 41, 76] := by
  have p : spell burst = !![96, 64; 32, 64] := by decide
  have q : spell beat = !![64, 0; 48, 64] := by decide
  have r : spell [true,false,true,true] = !![96, 256; 8, 64] := by decide
  have u : spell [false,true,true,true] = !![72, 64; 35, 88] := by decide
  simp only [leap, spell_append, p, q, r, u]
  decide

/-- Homogeneous change of coordinates from the scalar register. -/
def col (x y : ℤ) : Fin 2 → ℤ := ![2*x-26*y,x+14*y]

/-- The scalar value representing index n. -/
def load (n : ℕ) : ℤ := 64*(-8)^n

/-- An actual integer column for the register line. -/
def port (n : ℕ) : Fin 2 → ℤ := col (load n) 1

/-- Incidence at the two specified integer columns. -/
def Trip (a b : ℕ) : Prop :=
  ∃ (w : List Bool) (d : ℤ), d ≠ 0 ∧ spell w *ᵥ port a = d • port b

theorem blank_step (x y : ℤ) :
    spell blank *ᵥ col x y = (-64 : ℤ) • col (y + -8*(x-y)) y := by
  rw [blank_eq]
  funext i
  fin_cases i <;> simp [col, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The n-fold blank used to position a reciprocal. -/
def delay (n : ℕ) := (List.replicate n blank).flatten

theorem delayed (x y : ℤ) (n : ℕ) :
    spell (delay n) *ᵥ col x y = ((-64 : ℤ)^n) • col (y + (-8)^n*(x-y)) y := by
  induction n with
  | zero => simp [delay, spell]
  | succ n ih =>
    have eq : delay (n+1) = blank ++ delay n := by
      simp [delay, List.replicate_succ]
    rw [eq, spell_append, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, blank_step,
      smul_smul, pow_succ, pow_succ]
    congr 2
    ring

private theorem hit_back (x : ℤ) : spell back *ᵥ col x 1 = (8 : ℤ) • col (65*x+512) x := by
  rw [back_eq]
  funext i
  fin_cases i <;> simp [col, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem hit_leap (x : ℤ) :
    spell leap *ᵥ col x 1 = (2^42 : ℤ) • col (65*x-1) x := by
  rw [leap_eq, Matrix.smul_mulVec]
  funext i
  fin_cases i <;> simp [col] <;> ring

private theorem pay (x m : ℤ) : col (x*m) x = x • col m 1 := by
  funext i
  fin_cases i <;> simp [col] <;> ring

theorem decrease (n : ℕ) : Trip (n+1) n := by
  refine ⟨delay n ++ back, 8*((-64)^n * load (n+1)), ?_, ?_⟩
  · unfold load
    exact mul_ne_zero (by decide) (mul_ne_zero (pow_ne_zero _ (by decide))
      (mul_ne_zero (by decide) (pow_ne_zero _ (by decide))))
  · have eq : load (n+1) + (-8)^n*(65*load (n+1)+512-load (n+1)) =
        load (n+1)*load n := by
      unfold load
      rw [pow_succ]
      ring
    rw [spell_append, ← Matrix.mulVec_mulVec, port, hit_back, Matrix.mulVec_smul,
      delayed, eq, pay, smul_smul, smul_smul, mul_assoc, port]

theorem increase (n : ℕ) : Trip n (n+2) := by
  refine ⟨delay (n+2) ++ leap, 2^42*((-64)^(n+2) * load n), ?_, ?_⟩
  · unfold load
    exact mul_ne_zero (by decide) (mul_ne_zero (pow_ne_zero _ (by decide))
      (mul_ne_zero (by decide) (pow_ne_zero _ (by decide))))
  · have eq : load n + (-8)^(n+2)*(65*load n-1-load n) = load n*load (n+2) := by
      unfold load
      rw [pow_add]
      ring
    rw [spell_append, ← Matrix.mulVec_mulVec, port, hit_leap, Matrix.mulVec_smul,
      delayed, eq, pay, smul_smul, smul_smul, mul_assoc, port]

theorem Trip.trans {a b c : ℕ} (h : Trip a b) (g : Trip b c) : Trip a c := by
  obtain ⟨w,d,nd,hw⟩ := h
  obtain ⟨v,e,ne,hv⟩ := g
  exact ⟨v ++ w, d*e, mul_ne_zero nd ne, by
    rw [spell_append, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul, hv, smul_smul]⟩

theorem all (a b : ℕ) : Trip a b := by
  have down : Trip a 0 := by
    induction a with
    | zero => exact ⟨[],1,one_ne_zero,by simp [spell]⟩
    | succ n ih => exact (decrease n).trans ih
  induction b with
  | zero => exact down
  | succ n ih => exact ih.trans ((increase n).trans (decrease (n+1)))

end Pair

end

end MatrixMortality.RunBarrier
