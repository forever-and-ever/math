import MatrixMortality.ReturnExposure

/-!
# Reading the verdict of the finite prefix calculation

A successful branch either covers the padding after seven resets
or reaches one of the explicitly listed gate requests. The lists
below include the exponent at the gate itself.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Permitted locations and signatures of a gate in the census. -/
def Mark (w full : List ℤ) (h : ℤ) : Prop :=
  w = [2,0,0,0,0,0] ∨
  (w = [0,0,0,0,0,0] ∧ ∃ rest,
    (h = 0 ∧ full = 1::0::rest) ∨ (h = 2 ∧ full = 1::(-1)::rest)) ∨
  (w = [10,10,10,10,10,7,3,2,2,2,2,2,2] ∧ ∃ d rest, h = 2*d ∧
    full = 1::(-1)::d::rest ∧ (d = 0 ∨ d = 1 ∨ d = 2))

variable {q x : ℚ} {s : Place q} {g : Dial q} {i m : ℕ} {p : Jet} {e lo h j : ℤ}
  {bits w full rest : List ℤ}

theorem mark_of_exception (a : exceptional i p e h w bits = true) (u : Seen p e h)
    (f : Dial.Face s x h j) (past : bits.reverse ++ rest = full)
    (last : i%7 ≠ 4 → 2*(1-e-p 0*p 9) = j) : Mark w full h := by
  by_cases aligned : w = [2,0,0,0,0,0]
  · exact .inl aligned
  have notFour : i%7 ≠ 4 := by
    intro bad
    simp [exceptional,u.face,aligned,bad] at a
  have test := last notFour
  have pass : 1-e-p 0*p 9 = 0 ∨ (h = 0 ∨ h = 2) ∧ 1-e-p 0*p 9 = 2 := by
    have low := f.low
    omega
  have bit : ((1-e-p 0*p 9 == 0) || ((h == 0 || h == 2) && 1-e-p 0*p 9 == 2)) = true := by
    simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using pass
  simp only [exceptional,u.face,Bool.not_true,Bool.false_eq_true,if_false,
    beq_iff_eq,aligned,notFour] at a
  rw [bit,Bool.not_true,Bool.false_or] at a
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at a
  simp only [or_assoc] at a
  subst full
  rcases a with ⟨w0,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨w1,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact .inr (.inl ⟨w0,rest,.inl ⟨rfl,rfl⟩⟩)
  · exact .inr (.inl ⟨w0,rest,.inr ⟨rfl,rfl⟩⟩)
  · exact .inr (.inr ⟨w1,0,rest,rfl,rfl,by decide⟩)
  · exact .inr (.inr ⟨w1,1,rest,rfl,rfl,by decide⟩)
  · exact .inr (.inr ⟨w1,2,rest,rfl,rfl,by decide⟩)

/-- At a nonordinary prefix, a reset must survive the next recursion
and a gate must pass the exceptional check. -/
def Pass (m i : ℕ) (e : ℤ) (w bits : List ℤ) (p : Jet) : Prop :=
  ((e+p 0*p 8 = -1 ∨ e+p 0*p 8 = 1) → (i%7 ≠ 4 → e ≤ ((p 9).natAbs:ℤ)+2) →
    sweep m (i+1) (e-1) ((e+i)::w) bits (shave p e) = true) ∧
  (∀ h, (h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 4) → e = -1-h-p 0*p 8 →
    exceptional i p e h ((e+i)::w) bits = true)

theorem pass_of_sweep {r : Jet} {ds : List ℤ}
    (a : sweep (m+1) i lo w ds r = true) (signed : ReturnSpelling.signed r = true)
    (expose : (p,bits) ∈ extend i r ds) (lower : lo ≤ e) (parity : p 0 = turn e)
    (pending : ¬(ordinary w = true ∧ 0 ≤ e)) : Pass m i e w bits p := by
  rw [sweep,signed,Bool.not_true,Bool.false_or] at a
  have checks := List.all_eq_true.mp a (p,bits) expose
  dsimp only at checks
  obtain ⟨reset,gate⟩ := Bool.and_eq_true_iff.mp checks
  have openAt : (decide (lo ≤ e) && power e 0 == p 0 &&
      !(ordinary w && decide (0 ≤ e))) = true := by
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨lower,by rw [power_zero,parity]⟩,?_⟩
    by_cases present : ordinary w = true
    · have neg : ¬ 0 ≤ e := fun h => pending ⟨present,h⟩
      simp [neg]
    · simp [present]
  constructor
  · intro either bound
    have mem : e+p 0*p 8 ∈ ([-1,1] : List ℤ) := by simpa using either
    have follow := List.all_eq_true.mp reset _ mem
    have lim : (i%7 == 4 || decide (e ≤ ((p 9).natAbs:ℤ)+2)) = true := by
      by_cases eq : i%7=4
      · simp [eq]
      · rw [Bool.or_eq_true]
        exact .inr (decide_eq_true (bound eq))
    rw [add_sub_cancel_right,openAt,lim] at follow
    exact follow
  · intro h allowed eq
    have mem : h ∈ ([0,1,2,4] : List ℤ) := by simpa using allowed
    have follow := List.all_eq_true.mp gate h mem
    rw [← eq,openAt] at follow
    exact follow

end MatrixMortality.ReturnHinge
