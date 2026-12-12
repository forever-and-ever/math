import MatrixMortality.FiveState.Translation

/-!
# Killing the surviving line

A successful word maps everything into one line. Replaying that word with
a larger first wait realizes an affine reflection and expansion. Its scale
clears every denominator in the line's address. Translations before and after
the expansion can therefore take the line to the pole of the turn.
-/

namespace MatrixMortality.FiveState

open scoped Matrix

/-- A successful passage has zero slope. Increasing the first wait changes
only that slope. -/
def replay (U d : ℚ) : Plane := !![-d, U; 0, 1]

namespace Radix

variable (c : Radix)

/-- Affine coordinate of the line surviving a successful passage. -/
def survivor (body : List TagLetter) (w : List ℕ) :=
  1 - c.R^w.length + c.D * c.letters (stream body w)

private theorem action_after {body : List TagLetter} {w v : List ℕ} {d : ℚ}
    (hit : c.Hit body w) (size : v.length = w.length)
    (same : stream body v = stream body w) (change : c.charge v = c.charge w + d) :
    c.action body v = replay (c.survivor body w) d := by
  have t := c.R_pos
  have hd := c.dQ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [action, replay, passage, input, bill, survivor, same, size, change,
      c.charge_of_hit hit, c.places_of_hit hit, (pow_pos t w.length).ne'] <;>
    field_simp <;> ring

private theorem play_replay {body : List TagLetter} {w : List ℕ} (hit : c.Hit body w)
    (pos : ∀ n ∈ w, 0 < n) (k : ℕ) (even : Even k) :
    Plays (c.moves body) (replay (c.survivor body w) k) := by
  cases w with
  | nil => exact (c.nonempty_of_hit hit rfl).elim
  | cons n w =>
    let v := (n + c.s*k) :: w
    have same : stream body v = stream body (n :: w) := by
      have parity : RationalBlock.head (n + c.s*k) = RationalBlock.head n := by
        simp [RationalBlock.head, Nat.add_mod n (c.s*k), Nat.even_iff.mp (even.mul_left c.s)]
      simp [v, stream, parity]
    have change : c.charge v = c.charge (n :: w) + k := by
      have := c.sQ
      simp only [v, charge, Nat.cast_add, Nat.cast_mul]
      field_simp
      ring
    rw [← c.action_after (v := v) hit rfl same change]
    refine c.plays_action body v ?_
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact Nat.add_pos_left (pos n (by simp)) _
    · exact pos a (List.mem_cons_of_mem _ tail)

private theorem odd_power {j : ℕ} (odd : Odd j) : c.q ^ j ≡ c.q [MOD 2*c.p] := by
  have square : c.q ^ 2 ≡ 1 [MOD 2*c.p] := by
    obtain ⟨a, ha⟩ := c.even
    have next := c.next
    have eqn : c.q^2 = 1 + 2*c.p*(a+1) := by rw [← next, ha]; ring
    rw [eqn]
    exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl 1)).symm
  obtain ⟨k, rfl⟩ := odd
  rw [pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using (square.pow k).mul_right c.q

private theorem clearance {body : List TagLetter} {w : List ℕ} (hit : c.Hit body w)
    (front : body.head? = some .b) :
    ∃ W : ℕ, Odd W ∧ ∃ z : ℤ, W * c.survivor body w - c.s = 2*c.r * z := by
  obtain ⟨t, ht⟩ := c.stream_start hit front
  let n := (c.b+1)*w.length
  have length : n = t.length + 2 := by
    unfold n
    rw [← c.length_of_hit hit, ht]
    rfl
  have even : Even n := c.odd.add_one.mul_right _
  have residue : c.s ≡ c.q ^ (n+1) [MOD 2*c.p] :=
    (c.odd_power c.odd).trans (c.odd_power even.add_one).symm
  obtain ⟨d, hd⟩ := residue.dvd
  have base : (c.q : ℚ)^(n+1) - c.s = 2*c.p*(d : ℚ) := by exact_mod_cast hd
  have rpow : c.R ^ w.length = c.r^n := (pow_mul c.r (c.b+1) w.length).symm
  have stride : (c.q : ℚ)^(n+1) * c.R^w.length = c.q * (c.p : ℚ)^n := by
    rw [rpow, pow_succ', mul_assoc, c.r_clear]
  obtain ⟨a, ha⟩ := c.letters_clear t
  have letters_eq : (c.q : ℚ)^(n+1) * c.letters (stream body w) =
      c.q^2 * (c.p : ℚ)^2 * a := by
    have first : c.letters (stream body w) = c.r^2 * c.letters t := by
      simp [ht, letters, bit, RationalBlock.value]
      ring
    rw [length, first, pow_succ, pow_add, pow_two (c.q : ℚ)]
    have two := c.r_clear 2
    linear_combination (c.q : ℚ) * (c.p : ℚ)^2 * ha +
      (c.q : ℚ) * (c.q : ℚ)^t.length * c.letters t * two
  obtain ⟨b, hb⟩ := c.even
  have half : (c.p : ℚ) = 2*b := by
    rw [hb]; push_cast; ring
  let k : ℤ := d + b*((c.D : ℤ)*c.q^2*a - c.q*(c.p : ℤ)^t.length)
  have balance : (c.q : ℚ)^(n+1)*c.survivor body w - c.s = 2*c.p*(k : ℚ) := by
    rw [survivor, mul_add, mul_sub, stride, ← mul_assoc (c.q ^ (n+1) : ℚ) (c.D : ℚ),
      mul_right_comm _ (c.D : ℚ), letters_eq]
    dsimp only [k]
    push_cast
    have pexp : (c.p : ℚ)^n = (c.p : ℚ)^t.length * (c.p : ℚ)^2 :=
      by rw [length, pow_add]
    rw [pexp]
    linear_combination base +
      (c.p : ℚ) * (c.D*c.q^2*a - c.q*(c.p : ℚ)^t.length) * half
  refine ⟨c.q^(n+1), c.q_odd.pow, (c.q : ℤ)*k, ?_⟩
  push_cast
  rw [balance, r]
  have := c.qQ
  field_simp

private theorem counts (W : ℕ) (z : ℤ) :
    ∃ i j : ℕ, ((1+W : ℕ) : ℚ)*j - i = (z : ℚ) := by
  let j := z.toNat
  have le : z ≤ ((1+W)*j : ℕ) := by
    have h : j ≤ (1+W)*j := by rw [add_mul, one_mul]; omega
    exact le_trans (Int.self_le_toNat z) (by exact_mod_cast h)
  refine ⟨((((1+W)*j : ℕ) : ℤ) - z).toNat, j, ?_⟩
  have eqn : (((1+W)*j : ℕ) : ℤ) - (((((1+W)*j : ℕ) : ℤ) - z).toNat : ℤ) = z := by
    rw [Int.toNat_of_nonneg (by omega), sub_sub_cancel]
  exact_mod_cast eqn

private theorem finish {U : ℚ} {W i j : ℕ}
    (aligned : U - (1+W)*(U + j*(-2*c.r)) + i*(-2*c.r) = -(c.s : ℚ)) :
    replay U 0 * c.turn * shift (i*(-2*c.r)) * replay U (1+W) *
      shift (j*(-2*c.r)) * replay U 0 = 0 := by
  have hs := c.sQ
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [replay, turn, shift, Matrix.mul_apply, Fin.sum_univ_succ]
  · field_simp
    linear_combination U*c.r * aligned
  · field_simp
    linear_combination c.r * aligned

theorem mortal_of_hit {body : List TagLetter} {w : List ℕ} (hit : c.Hit body w)
    (pos : ∀ n ∈ w, 0 < n) (front : body.head? = some .b) :
    IsMortal (c.moves body) := by
  obtain ⟨W, odd, z, balance⟩ := c.clearance hit front
  obtain ⟨i, j, difference⟩ := counts W z
  have cut := c.play_replay hit pos 0 (by decide)
  have changed := c.play_replay hit pos (1+W) (by rw [add_comm]; exact odd.add_one)
  have before := (c.translation body).pow j
  have after := (c.translation body).pow i
  rw [shift_pow] at before after
  push_cast at cut changed difference
  have product := (((((cut.mul (c.plays_turn body)).mul after).mul changed).mul before).mul cut)
  have aligned : c.survivor body w - (1+W)*(c.survivor body w + j*(-2*c.r)) +
      i*(-2*c.r) = -(c.s : ℚ) := by
    linear_combination 2*c.r*difference - balance
  rw [c.finish aligned] at product
  exact product.mortal

theorem mortal_iff_match {body : List TagLetter} (long : c.b ≤ body.length)
    (front : body.head? = some .b) :
    IsMortal (c.moves body) ↔ RationalBlock.Match (c.b+1) (body.drop c.b) body := by
  constructor
  · intro mortal
    obtain ⟨w, hit⟩ := c.hit_of_mortal mortal
    exact c.match_of_hit hit long
  · intro halts
    obtain ⟨w, pos, hit⟩ := c.hit_of_match long halts
    exact c.mortal_of_hit hit pos front

end Radix
end MatrixMortality.FiveState
