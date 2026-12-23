import MatrixMortality.TransitStation

/-!
# Exact directed reachability on each stationary region

Reversing the raw word from the reflected point exposes the part
of its determinant not spent on the forward column.
-/

namespace MatrixMortality.Transit

open PowerSlice

variable {n p q u v x y k : ℤ}

theorem Run.denominator (path : Run n p q x y) : y ≡ q [ZMOD n] := by
  induction path with
  | start => exact Int.ModEq.refl _
  | shift _ ih => exact ih
  | bend _ ih => simpa using ih

private def mirror (n p q : ℤ) : ℤ := -(n*p) - (n-1)*q

private theorem Run.rewind (path : Run n p q x y) :
    ∃ i : ℕ, Run n (mirror n x y) (n*y) (n^i * mirror n p q) (n^i * (n*q)) := by
  induction path with
  | start => exact ⟨0, by simp [Run.start]⟩
  | @shift x y _ ih =>
    obtain ⟨i, word⟩ := ih
    have undo := (Run.start (n := n) (p := mirror n (x+y) y) (q := n*y)).shift
    have top : mirror n (x+y) y + n*y = mirror n x y := by unfold mirror; ring
    exact ⟨i, (top ▸ undo : Run n (mirror n (x+y) y) (n*y) (mirror n x y) (n*y)).trans word⟩
  | @bend x y _ ih =>
    obtain ⟨i, word⟩ := ih
    have undo : Run n (mirror n (n*x) (y-n*x)) (n*(y-n*x))
        (n * mirror n x y) (n * (n*y)) := by
      have top : mirror n (n*x) (y-n*x) = mirror n x y := by unfold mirror; ring
      rw [top]
      convert (Run.start (n := n) (p := mirror n x y) (q := n*(y-n*x))).bend using 1
      unfold mirror
      ring
    refine ⟨i+1, ?_⟩
    rw [pow_succ', mul_assoc, mul_assoc n (n^i)]
    exact undo.trans (word.scale n)

private theorem Run.descale {a b : ℤ} (path : Run n a b x y)
    (top : a = k*p) (bottom : b = k*q) :
    ∃ z w : ℤ, Run n p q z w ∧ x = k*z ∧ y = k*w := by
  induction path with
  | start => exact ⟨_, _, Run.start, top, bottom⟩
  | shift _ ih =>
    obtain ⟨z, w, past, rfl, rfl⟩ := ih
    exact ⟨_, _, past.shift, (mul_add ..).symm, rfl⟩
  | bend _ ih =>
    obtain ⟨z, w, past, rfl, rfl⟩ := ih
    exact ⟨_, _, past.bend, by ring, by ring⟩

private theorem splitWeight {d : ℤ} (scaled : Run n (k*p) (k*q) (d*x) (d*y))
    (kn : k ≠ 0) (prim : IsCoprime x y) :
    ∃ w : ℤ, d = k*w ∧ Run n p q (w*x) (w*y) := by
  obtain ⟨z, t, word, dx, dy⟩ := scaled.descale rfl rfl
  obtain ⟨a, b, ab⟩ := prim
  have eq : d = k*(a*z+b*t) := by
    linear_combination -d * ab + a * dx + b * dy
  have h (v u : ℤ) (e : d*v = k*u) : u = (a*z+b*t)*v := by
    refine mul_left_cancel₀ kn ?_
    rw [← mul_assoc, ← eq, e]
  exact ⟨_, eq, by rw [← h x z dx, ← h y t dy]; exact word⟩

private theorem fixedPart {a b r s : ℤ}
    (word : Run n p (b*r) (k*x) (k*(b*s))) (fact : n = a*b) (bn : b ≠ 0)
    (unit : IsCoprime r a) : k*s ≡ r [ZMOD a] ∧ IsCoprime k a := by
  have div : a*b ∣ b*(r-k*s) := by
    rw [← fact, mul_sub, mul_left_comm b k]
    exact Int.modEq_iff_dvd.mp word.denominator
  have hit := Int.modEq_iff_dvd.mpr (Int.dvd_of_mul_dvd_mul_left bn
    (show b*a ∣ b*(r-k*s) by rwa [mul_comm b a]))
  exact ⟨hit, (coprimeOfMod hit.symm unit).of_mul_left_left⟩

namespace Lane

variable {l : Lane} {r s t : ℕ} {w : ℤ}

private theorem Station.dual (point : l.Station p r) :
    ∃ u : ℤ, mirror l.n p ((l.b : ℤ)*r) = (l.b : ℤ)^2*u ∧
      IsCoprime u ((l.a : ℤ)*r) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp point.slot
  let u := k - (l.a : ℤ)*r
  have value : (l.b : ℤ)*u = -(l.a : ℤ)*p - ((l.n : ℤ)-1)*r := by
    rw [l.prod]
    unfold u
    linear_combination -hk
  have left : (l.b : ℤ)*u ≡ r [ZMOD (l.a : ℤ)] := by
    refine Int.modEq_iff_add_fac.mpr ⟨p+(l.b : ℤ)*r, ?_⟩
    rw [value, l.prod]
    ring
  have right : (l.b : ℤ)*u ≡ -(l.a : ℤ)*p [ZMOD (r : ℤ)] :=
    Int.modEq_iff_add_fac.mpr ⟨l.n-1, by rw [value]; ring⟩
  have ra := point.free.of_isCoprime_of_dvd_right
    (show (l.a : ℤ) ∣ l.n by rw [l.prod]; exact dvd_mul_right ..)
  have first := (coprimeOfMod left.symm ra).of_mul_left_right
  have second : IsCoprime (-(l.a : ℤ)*p) (r : ℤ) := by simpa using point.unit.neg_left
  refine ⟨u, ?_, first.mul_right (coprimeOfMod right.symm second).of_mul_left_right⟩
  rw [mirror, pow_two, mul_assoc, value, l.prod]
  ring

private theorem reflection (start : l.Station p r) (finish : l.Station w s) (kn : k ≠ 0)
    (word : Run l.n p ((l.b : ℤ)*r) (k*w) (k*((l.b : ℤ)*s))) :
    ∃ (i : ℕ) (d : ℤ), (l.n : ℤ)^i = k*d ∧
      d*r ≡ s [ZMOD (l.b : ℤ)] ∧ IsCoprime d (l.b : ℤ) := by
  obtain ⟨u, pre, prim⟩ := start.dual
  obtain ⟨v, post, -⟩ := finish.dual
  obtain ⟨i, back⟩ := word.rewind
  have scaled : Run l.n (k*(l.b : ℤ)^2*v) (k*(l.b : ℤ)^2*(l.a*s))
      ((l.n : ℤ)^i*(l.b : ℤ)^2*u) ((l.n : ℤ)^i*(l.b : ℤ)^2*(l.a*r)) := by
    have top : mirror l.n (k*w) (k*((l.b : ℤ)*s)) = k*((l.b : ℤ)^2*v) := by
      rw [← post, mirror, mirror]
      ring
    rw [top, pre] at back
    convert back using 1
    · ring
    · rw [l.prod]
      ring
    · ring
    · rw [l.prod]
      ring
  have live := pow_ne_zero 2 l.bpos.ne'
  obtain ⟨d, eq, rev⟩ := splitWeight scaled (mul_ne_zero kn live) prim
  have split : (l.n : ℤ)^i = k*d := by
    refine mul_right_cancel₀ live ?_
    rw [eq]
    ring
  have unit := finish.free.of_isCoprime_of_dvd_right
    (show (l.b : ℤ) ∣ l.n by rw [l.prod]; exact dvd_mul_left ..)
  exact ⟨i, d, split, fixedPart rev (l.prod.trans (mul_comm ..)) l.apos.ne' unit⟩

private theorem weights {d : ℤ} {i : ℕ} (split : (l.n : ℤ)^i = k*d)
    (left : IsCoprime k (l.a : ℤ)) (right : IsCoprime d (l.b : ℤ)) :
    k = (l.b : ℤ)^i ∧ d = (l.a : ℤ)^i ∨
      k = -(l.b : ℤ)^i ∧ d = -(l.a : ℤ)^i := by
  have eq : (l.b : ℤ)^i * (l.a : ℤ)^i = k*d := by
    rw [← split, l.prod, mul_pow, mul_comm]
  have small := left.pow_right (n := i) |>.dvd_of_dvd_mul_right
    (show k ∣ (l.b : ℤ)^i * (l.a : ℤ)^i from ⟨_, eq⟩)
  have large := right.symm.pow_left (m := i) |>.dvd_of_dvd_mul_right
    (show (l.b : ℤ)^i ∣ k*d from ⟨_, eq.symm⟩)
  have same := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr small)
    (Int.natAbs_dvd_natAbs.mpr large)
  have nz := pow_ne_zero i l.bpos.ne'
  rcases Int.natAbs_eq_natAbs_iff.mp same with pos | neg
  · exact .inl ⟨pos, (mul_left_cancel₀ nz (by rw [eq, pos])).symm⟩
  · refine .inr ⟨neg, ?_⟩
    refine mul_left_cancel₀ (neg_ne_zero.mpr nz) ?_
    rw [neg_mul_neg, eq, neg]

/-- Necessary and sufficient condition on each stationary profile,
without assuming the endpoints are in the clean subregion. -/
theorem stationary_iff (sieve : SquareSieve) (start : l.Station p r) (finish : l.Station w s)
    (clock : l.Dial t) :
    Hit l.n p ((l.b : ℤ)*r) w ((l.b : ℤ)*s) ↔
      ∃ i : ℕ, (s : ℤ) ≡ (t : ℤ)^i*r [ZMOD (l.n : ℤ)] ∨
        (s : ℤ) ≡ -(t : ℤ)^i*r [ZMOD (l.n : ℤ)] := by
  refine ⟨?_, fun ⟨i, eq⟩ => stationary sieve start finish clock i eq⟩
  rintro ⟨k, kn, word⟩
  have unit := start.free.of_isCoprime_of_dvd_right
    (show (l.a : ℤ) ∣ l.n by rw [l.prod]; exact dvd_mul_right ..)
  obtain ⟨step, ka⟩ := fixedPart word l.prod l.bpos.ne' unit
  obtain ⟨i, d, split, back, db⟩ := reflection start finish kn word
  have ab : (l.b : ℤ)^i * ((t : ℤ)^i*r) ≡ r [ZMOD (l.a : ℤ)] := by
    rw [← mul_assoc, ← mul_pow]
    simpa using (clock.left.pow i).mul_right (r : ℤ)
  have next := (clock.right.pow i).mul_right (r : ℤ)
  refine ⟨i, ?_⟩
  rw [l.prod]
  rcases weights split ka db with ⟨pos, plus⟩ | ⟨neg, minus⟩
  · have atA := (pos ▸ step : (l.b : ℤ)^i*s ≡ r [ZMOD (l.a : ℤ)])
    have atB := (plus ▸ back : (l.a : ℤ)^i*r ≡ s [ZMOD (l.b : ℤ)])
    exact .inl (merge l.apart (cancelMod l.apart.symm.pow_left (atA.trans ab.symm))
      (atB.symm.trans next.symm))
  · have atA : (l.b : ℤ)^i*s ≡ -(r : ℤ) [ZMOD (l.a : ℤ)] := by simpa [neg] using step.neg
    have atB : -(l.a : ℤ)^i*r ≡ s [ZMOD (l.b : ℤ)] := minus ▸ back
    refine .inr (merge l.apart (cancelMod (l.apart.symm.pow_left (m := i)) ?_) ?_)
    · simpa using atA.trans ab.neg.symm
    · exact atB.symm.trans (by simpa using next.neg.symm)

end Lane

end MatrixMortality.Transit
