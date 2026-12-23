import MatrixMortality.FerrersLift

/-!
# A finite cover implies a solid patch of diagram values

The numerical obligations are bounds on the board, two rectangle
inclusions (the central box and the local cuts), and a bounded
check for small positive values. The checker supplies them by
ordinary integer arithmetic outside the kernel.
-/

namespace MatrixMortality.Ferrers

/-- Exchange bases, swapping both real and modular coordinates. -/
def Board.swap (s : Board) : Board := fun y x v u => s x y u v

/-- Real window common to the two bases. -/
def Window (x : ℚ) : Prop := 11/10 < x ∧ x < 9/8

/-- A postfixed set of boxes for the strip rules. -/
structure Cover (s : Board) : Prop where
  size : ∀ {x y u v}, s x y u v → 1/32 ≤ x ∧ x < 64 ∧ 1/243 ≤ y ∧ y < 729
  central : ∀ {x y v}, Window x → Window y → v < 32 → Odd v → s x y 1 v
  moves : ∀ {x y u v}, u < 243 → v < 64 → s x y (u%81) (v%32) →
    Cut s 2 3 4 5 x y u v ∨ Cut s.swap 3 2 5 4 y x v u
  bottom : ∀ {n P Q}, 20000 ≤ n → n < 2097152 → P < 26 → Q < 19 →
    Mark s 2 3 4 5 n P Q → Ink P Q n

variable {n P Q : ℕ} {s : Board}

private theorem swap {a b h k : ℕ} (hit : Mark s.swap a b h k n P Q) :
    Mark s b a k h n Q P := by
  obtain ⟨x, y, u, v, hx, hy, hu, hv, slot⟩ := hit
  exact ⟨y, x, v, u, hy, hx, hv, hu, slot⟩

private theorem base (cover : Cover s) (floor : 20000 ≤ n) (small : n < 2097152)
    (hit : Mark s 2 3 4 5 n P Q) : Ink P Q n := by
  refine cover.bottom floor small ?_ ?_ hit
  · obtain ⟨x, y, _, _, hx, _, _, _, slot⟩ := hit
    have low := (cover.size slot).1
    by_contra! high
    have h : (2:ℚ)^26 ≤ (↑(2:ℕ):ℚ)^P :=
      by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) high
    have size : (2097152:ℚ) ≤ n := by
      rw [hx]
      exact (show (2097152:ℚ) ≤ 2^26*(1/32) by norm_num).trans
        (mul_le_mul h low (by norm_num) (by positivity))
    exact small.not_ge (by exact_mod_cast size)
  · obtain ⟨x, y, _, _, _, hy, _, _, slot⟩ := hit
    have low := (cover.size slot).2.2.1
    by_contra! high
    have h : (3:ℚ)^19 ≤ (↑(3:ℕ):ℚ)^Q :=
      by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) high
    have size : (2097152:ℚ) ≤ n := by
      rw [hy]
      exact (show (2097152:ℚ) ≤ 3^19*(1/243) by norm_num).trans
        (mul_le_mul h low (by norm_num) (by positivity))
    exact small.not_ge (by exact_mod_cast size)

private theorem next (cover : Cover s) (high : 2097152 ≤ n) (hit : Mark s 2 3 4 5 n P Q) :
    0 < P ∧ 0 < Q ∧ (Step s 2 3 4 5 n P Q ∨ Step s.swap 3 2 5 4 n Q P) := by
  obtain ⟨x, y, u, v, hx, hy, hu, hv, slot⟩ := hit
  have large : (2097152:ℚ) ≤ n := by exact_mod_cast high
  obtain ⟨_, width, _, height⟩ := cover.size slot
  have pp : 0 < P := by
    by_contra! fail
    rw [Nat.eq_zero_of_le_zero fail, pow_zero, one_mul] at hx
    linarith only [hx, large, width]
  have qp : 0 < Q := by
    by_contra! fail
    rw [Nat.eq_zero_of_le_zero fail, pow_zero, one_mul] at hy
    linarith only [hy, large, height]
  refine ⟨pp, qp, ?_⟩
  obtain ⟨i, small, lo, left⟩ := refineResidue
    (by decide : 2*122 ≡ 1 [MOD 3*3^4]) (by decide) (by decide) hu
  obtain ⟨j, short, hi, right⟩ := refineResidue
    (by decide : 3*43 ≡ 1 [MOD 2*2^5]) (by decide) (by decide) hv
  have ready : s x y (i%81) (j%32) := by
    change s x y (i%3^4) (j%2^5)
    rw [lo, hi]
    exact slot
  rcases cover.moves small short ready with row | col
  · exact Or.inl (row.step (by decide) (by decide) (by decide) high pp qp hx hy left
      (right.of_mul_left _))
  · exact Or.inr (col.step (by decide) (by decide) (by decide) high qp pp hy hx right
      (left.of_mul_left _))

/-- Every value represented on the board has a diagram in its own rectangle. -/
theorem Cover.ink (cover : Cover s) (floor : 20000 ≤ n) (hit : Mark s 2 3 4 5 n P Q) :
    Ink P Q n := by
  induction bound : P+Q using Nat.strong_induction_on generalizing n P Q with
  | h k ih =>
    rcases lt_or_ge n 2097152 with small | high
    · exact base cover floor small hit
    obtain ⟨pp, qp, row | col⟩ := next cover high hit
    · rcases row with skip | ⟨j, m, le, funding, sum, tag⟩
      · exact (ih _ (by omega : P-1+Q < k) floor skip rfl).relax (Nat.sub_le _ _) le_rfl
      · have sub := ih _ (by omega : j+(Q-1) < k) funding tag rfl
        simpa only [Nat.sub_add_cancel qp] using sub.row le sum
    · rcases col with skip | ⟨j, m, le, funding, sum, tag⟩
      · exact (ih _ (by omega : P+(Q-1) < k) floor (swap skip) rfl).relax le_rfl (Nat.sub_le _ _)
      · have sub := ih _ (by omega : P-1+j < k) funding (swap tag) rfl
        simpa only [Nat.sub_add_cancel pp] using sub.column le sum

/-- The window needs just one residue at three and every odd residue at two. -/
theorem Cover.patch (cover : Cover s) (floor : 20000 ≤ n)
    (left : Window ((n:ℚ)/2^P)) (right : Window ((n:ℚ)/3^Q))
    (unit : n ≡ 2^P [MOD 81]) (odd : Odd n) : Ink P Q n := by
  have power : 3^Q * 11^Q ≡ 1 [MOD 32] := by
    simpa only [mul_pow, one_pow] using (show 3*11 ≡ 1 [MOD 32] by decide).pow Q
  have residue : n ≡ 3^Q * (11^Q*n) [MOD 32] := by
    rw [← mul_assoc]
    simpa using (power.mul_right n).symm
  have rightOdd : Odd ((11^Q*n)%32) := by
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 32)]
    exact Nat.odd_iff.mp (((by decide : Odd (11:ℕ)).pow).mul odd)
  exact cover.ink floor ⟨_, _, 1, 11^Q*n, by push_cast; field_simp, by push_cast; field_simp,
    by rw [mul_one]; exact unit, residue,
    cover.central left right (Nat.mod_lt _ (by decide)) rightOdd⟩

end MatrixMortality.Ferrers
