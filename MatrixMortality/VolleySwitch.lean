import MatrixMortality.VolleyAim

/-!
# A choice of two signs at the same tag

Two positive orientations and two negative orientations end in
the same tag class. Exactly one choice flips the quadratic sign.
-/

namespace MatrixMortality.Volley.Gear

open PowerSlice Transit
open scoped NumberTheorySymbols

variable {g : Gear} {r s : ℕ} {x y e : ℤ} {can : ℕ → ℤ → Prop}

/-- An ordinary crossing to an arbitrarily large prime, retaining
the two Jacobi symbols for the switch. -/
theorem hop (here : g.Live r) (xr : IsCoprime x (r : ℤ)) (sign : e*e = 1) (bound : ℕ) :
    ∃ (s : ℕ) (y : ℤ), bound < s ∧ g.Shot r x s y e ∧ IsCoprime y (s : ℤ) ∧
      (s : ℤ) ≡ e*((g.δ : ℤ)*r) [ZMOD (g.L : ℤ)] ∧
      J(x | r) = J(e*s | r) ∧ J(y | s) = J(-e*r | s) := by
  have su (a : ℤ) : IsCoprime e a := ⟨e, 0, by simpa using sign⟩
  have target := (su _).mul_left (g.unit.mul_left here.unit)
  obtain ⟨s, high, prime, sl, sr⟩ := splitPrime g.pos here.pos here.unit.symm target
    ((su _).mul_left xr) (bound+(g.cost*r).toNat)
  have there : g.Live s := ⟨prime.pos, coprimeOfMod sl.symm target⟩
  have tag : e*s ≡ (g.δ : ℤ)*r [ZMOD (g.L : ℤ)] := by
    simpa only [← mul_assoc, sign, one_mul] using sl.mul_left e
  have aim : e*s ≡ x [ZMOD (r : ℤ)] := by
    simpa only [← mul_assoc, sign, one_mul] using sr.mul_left e
  have rs := (coprimeOfMod aim.symm xr).of_mul_left_right.symm
  obtain ⟨y, ys, hit⟩ := g.v.quotient g.u there.unit ((su _).neg_left.mul_left rs)
  have mark : g.v.val*y ≡ -e*(g.u.val*r) [ZMOD (s : ℤ)] := by
    rw [mul_left_comm (-e)]
    exact hit
  exact ⟨s, y, by omega, neutral here there sign (.inr (by omega)) tag aim mark,
    ys, sl, symbol aim.symm, g.v.erase g.u there.unit hit⟩

private theorem swapSame (ro : Odd r) (so : Odd s) (tag : (s : ℤ) ≡ r [ZMOD 4]) :
    J(r | s) = J(-1 | r)*J(s | r) := by
  have mod : (s : ℤ) % 4 = (r : ℤ) % 4 := tag
  have low := Nat.odd_iff.mp ro
  have high := Nat.odd_iff.mp so
  rw [← jacobiSym.quadratic_reciprocity_if low high, jacobiSym.at_neg_one ro,
    ZMod.χ₄_nat_eq_if_mod_four, if_neg (show r % 2 ≠ 0 by omega)]
  by_cases one : r % 4 = 1
  · rw [if_pos one, if_neg (by omega), one_mul]
  · rw [if_neg one, if_pos (by omega), neg_one_mul]

private theorem signs (ro : Odd r) (so : Odd s) (dir : e*e = 1)
    (left : J(x | r) = J(e*s | r)) (right : J(y | s) = J(-e*r | s)) :
    ((s : ℤ) ≡ r [ZMOD 4] → J(y | s) = J(x | r)) ∧
    ((s : ℤ) ≡ -(r : ℤ) [ZMOD 4] → J(y | s) = e*J(-1 | s)*J(x | r)) := by
  have choices := sq_eq_one_iff.mp (show e^2 = 1 by rw [sq, dir])
  have sqr := signSquare (isCoprime_one_left.neg_left : IsCoprime (-1 : ℤ) (r : ℤ))
  rcases choices with rfl | rfl
  · simp only [one_mul, neg_one_mul] at left right ⊢
    constructor
    · intro tag
      have same : J(-1 | s) = J(-1 | r) := by
        have mod : (s : ℤ) % 4 = (r : ℤ) % 4 := tag
        rw [jacobiSym.at_neg_one ro, jacobiSym.at_neg_one so, ZMod.χ₄_nat_eq_if_mod_four,
          ZMod.χ₄_nat_eq_if_mod_four, Nat.odd_iff.mp ro, Nat.odd_iff.mp so,
          show s % 4 = r % 4 by omega]
      rw [right, minus r, same, swapSame ro so tag, ← mul_assoc, ← sq, sqr, one_mul, left]
    · intro tag
      rw [right, minus r, swapOpposite ro tag, left]
  · simp only [neg_neg, one_mul, neg_one_mul] at left right ⊢
    constructor
    · intro tag
      rw [right, swapSame ro so tag, left, minus s]
    · intro tag
      rw [right, swapOpposite ro tag, left, minus s, ← mul_assoc, neg_mul,
        mul_comm J(-1 | s), opposite ro tag, neg_neg, one_mul]

private theorem twice (fire : g.Fires can) (stock : can r x) (here : g.Live r)
    (xr : IsCoprime x (r : ℤ)) (dir : e*e = 1) :
    ∃ (s : ℕ) (y : ℤ), can s y ∧ g.Live s ∧ IsCoprime y (s : ℤ) ∧
      (s : ℤ) ≡ (g.δ : ℤ)^2*r [ZMOD (g.L : ℤ)] ∧
      (e*g.δ ≡ 1 [ZMOD 4] → J(y | s) = J(x | r)) ∧
      (e*g.δ ≡ -1 [ZMOD 4] → J(y | s) = -J(x | r)) := by
  obtain ⟨i, z, -, first, zi, il, k, l⟩ := hop here xr dir 0
  obtain ⟨s, y, -, second, ys, sl, m, n⟩ := hop first.there zi dir 0
  have tag : (s : ℤ) ≡ (g.δ : ℤ)^2*r [ZMOD (g.L : ℤ)] := by
    refine (sl.trans ((il.mul_left _).mul_left e)).trans ?_
    convert Int.ModEq.refl ((g.δ : ℤ)^2*r) using 1
    linear_combination (g.δ : ℤ)^2*r * dir
  have a := signs here.odd first.there.odd dir k l
  have b := signs first.there.odd second.there.odd dir m n
  have i4 : (i : ℤ) ≡ e*g.δ*r [ZMOD 4] := by rw [mul_assoc]; exact il.of_dvd g.fourDiv
  have s4 : (s : ℤ) ≡ e*g.δ*i [ZMOD 4] := by rw [mul_assoc]; exact sl.of_dvd g.fourDiv
  refine ⟨s, y, fire (fire stock first) second, second.there, ys, tag, ?_, ?_⟩
  · intro plus
    have ir : (i : ℤ) ≡ r [ZMOD 4] := by simpa using i4.trans (plus.mul_right _)
    have si : (s : ℤ) ≡ i [ZMOD 4] := by simpa using s4.trans (plus.mul_right _)
    exact (b.1 si).trans (a.1 ir)
  · intro neg
    have ir : (i : ℤ) ≡ -(r : ℤ) [ZMOD 4] := by simpa using i4.trans (neg.mul_right _)
    have si : (s : ℤ) ≡ -(i : ℤ) [ZMOD 4] := by simpa using s4.trans (neg.mul_right _)
    rw [b.2 si, a.2 ir,
      show e*J(-1 | s)*(e*J(-1 | i)*J(x | r)) =
        e*e*(J(-1 | i)*J(-1 | s))*J(x | r) by ring,
      dir, opposite first.there.odd si, one_mul, neg_one_mul]

/-- The last two ordinary crossings choose the sign needed by the
four adjustable crossings. -/
theorem Fires.finish (sieve : SquareSieve) (fire : g.Fires can) (stock : can r x)
    (here : g.Live r) (there : g.Live s) (xr : IsCoprime x (r : ℤ)) (ys : IsCoprime y (s : ℤ))
    (tag : (s : ℤ) ≡ (g.δ : ℤ)^6*r [ZMOD (g.L : ℤ)]) : can s y := by
  obtain ⟨e, dir, plus⟩ : ∃ e : ℤ, e*e = 1 ∧ e*g.δ ≡ 1 [ZMOD 4] := by
    rcases g.parity with pos | neg
    · exact ⟨1, by decide, by simpa using pos⟩
    · exact ⟨-1, by decide, by simpa using neg.neg⟩
  have aim {i : ℕ} (ir : (i : ℤ) ≡ (g.δ : ℤ)^2*r [ZMOD (g.L : ℤ)]) :
      (s : ℤ) ≡ (g.δ : ℤ)^4*i [ZMOD (g.L : ℤ)] := by
    refine tag.trans ?_
    rw [show (g.δ : ℤ)^6*r = (g.δ : ℤ)^4*((g.δ : ℤ)^2*r) by ring]
    exact ir.symm.mul_left _
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((signSquare xr).trans (signSquare ys).symm) with eq | neg
  · obtain ⟨i, z, next, live, zi, ir, keep, -⟩ := twice fire stock here xr dir
    exact fire.aim sieve next live there zi ys (aim ir) ((keep plus).trans eq)
  · obtain ⟨i, z, next, live, zi, ir, -, flip⟩ :=
      twice fire stock here xr (e := -e) (by rw [neg_mul_neg, dir])
    have opposite : -e*g.δ ≡ -1 [ZMOD 4] := by rw [neg_mul]; exact plus.neg
    exact fire.aim sieve next live there zi ys (aim ir) (by rw [flip opposite, neg, neg_neg])

end MatrixMortality.Volley.Gear
