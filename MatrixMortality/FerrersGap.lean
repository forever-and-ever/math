import MatrixMortality.Ferrers

/-! # Holes among the weights of unrestricted Young diagrams -/

namespace MatrixMortality.Ferrers

variable {i j x : ℕ} {ds : List ℕ}

private theorem sign (w : List Bool) (x : ℕ) :
    2 ^ w.count true * x + 3 ^ w.count false ≠ edge 2 3 (rows w) := by
  induction w generalizing x with
  | nil => simp [rows, edge]
  | cons t w ih =>
    cases t with
    | true =>
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
        rows, pow_succ, mul_assoc]
      exact ih (2 * x)
    | false =>
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        rows, edge, pow_succ]
      let p := 2 ^ w.count true
      have cop : Nat.Coprime 3 p := ((by decide : Nat.Coprime 2 3).pow_left _).symm
      intro eq
      cases x with
      | zero =>
        rw [mul_zero, zero_add] at eq
        have div : 3 ∣ p := (Nat.dvd_add_iff_left (dvd_mul_right 3 (edge 2 3 (rows w)))).mpr
          ⟨3 ^ w.count false, eq.symm.trans (Nat.mul_comm _ _)⟩
        exact (by decide : (3 : ℕ) ≠ 1) (cop.eq_one_of_dvd div)
      | succ x =>
        rw [Nat.mul_succ] at eq
        have sum : p * x + 3 ^ w.count false * 3 = 3 * edge 2 3 (rows w) := by
          dsimp [p]
          omega
        have div : 3 ∣ p * x := (Nat.dvd_add_iff_left (dvd_mul_left 3 (3 ^ w.count false))).mpr
          ⟨_, sum⟩
        obtain ⟨z, hz⟩ := cop.dvd_of_dvd_mul_left div
        refine ih z (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) ?_)
        rw [hz] at sum
        calc
          _ = p * (3 * z) + 3 ^ w.count false * 3 := by dsimp [p]; ring
          _ = _ := sum

/-- The missing value would send a nonnegative integer to −1. -/
theorem box_gap (fit : Fits i ds) (size : ds.length = j) :
    2 * mass 2 3 ds ≠ 2 ^ (i+1) * x + 3 ^ j + 1 := by
  obtain ⟨w, width, rfl⟩ := outline fit
  have height := (rectangle w).2
  have total := sum_edge (by decide : 0 < 2) (by decide : 0 < 3) (rows w)
  have bad := sign w x
  rw [← height, width] at bad
  rw [← size, pow_succ, mul_assoc, mul_left_comm]
  omega

private theorem bars (d : ℕ) : bar 2 d + 1 = 2 ^ d := by
  simpa using rim (by decide : 0 < 2) d

private theorem pad_zero (i j : ℕ) :
    Fits i (List.replicate j 0) ∧ mass 2 3 (List.replicate j 0) = 0 := by
  induction j generalizing i with
  | zero => simp [Fits, mass]
  | succ j ih => simp [List.replicate_succ, Fits, mass, bar, (ih 0).1, (ih 0).2]

private theorem thin (fit : Fits 0 ds) : mass 2 3 ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have eq : d = 0 := Nat.eq_zero_of_le_zero fit.1
    subst d
    simp [mass, bar, ih fit.2]

private theorem pad (fit : Fits i ds) (small : 2 * mass 2 3 ds + 1 < 3 ^ (j+1)) :
    ∃ hs, Fits i hs ∧ hs.length = j ∧ mass 2 3 hs = mass 2 3 ds := by
  induction j generalizing i ds with
  | zero =>
    exact ⟨[], trivial, rfl, by rw [mass]; omega⟩
  | succ j ih =>
    by_cases empty : mass 2 3 ds = 0
    · have h := pad_zero i (j+1)
      exact ⟨_, h.1, List.length_replicate, h.2.trans empty.symm⟩
    cases ds with
    | nil => exact False.elim (empty rfl)
    | cons d ds =>
      have pos : 0 < bar 2 d := by
        cases d with
        | zero => exact False.elim (empty (by simp [mass, bar, thin fit.2]))
        | succ d => rw [bar]; omega
      rw [mass, pow_succ] at small
      obtain ⟨hs, hf, hl, hm⟩ := ih fit.2 (by omega)
      exact ⟨d :: hs, ⟨fit.1, hf⟩, by simp [hl], by rw [mass, mass, hm]⟩

/-- The two bounds on weight alone put a diagram in its rectangle. -/
theorem enclose (shape : ∃ w, Fits w ds)
    (width : mass 2 3 ds + 1 < 2 ^ (i+1)) (height : 2 * mass 2 3 ds + 1 < 3 ^ (j+1)) :
    ∃ hs, Fits i hs ∧ hs.length = j ∧ mass 2 3 hs = mass 2 3 ds := by
  refine pad ?_ height
  obtain ⟨w, fit⟩ := shape
  cases ds with
  | nil => exact trivial
  | cons d ds =>
    refine ⟨?_, fit.2⟩
    have bound := bars d
    rw [mass] at width
    by_contra! over
    have large := Nat.pow_le_pow_right (by decide : 0 < 2) over
    omega

/-- A gap with no restriction on the width or height of the diagram. -/
theorem gap (shape : ∃ w, Fits w ds)
    (lo : 3 ^ j + 3 < 2 ^ (i+1)) (hi : 2 ^ (i+1) + 2 < 2 * 3 ^ j) :
    2 * mass 2 3 ds ≠ 2 ^ (i+1) + 3 ^ j + 1 := by
  intro eq
  obtain ⟨hs, hf, hl, hm⟩ := enclose (i := i) (j := j) shape (by omega)
    (by rw [pow_succ]; omega)
  exact box_gap (x := 1) hf hl (by rw [hm, eq, mul_one])

end MatrixMortality.Ferrers
