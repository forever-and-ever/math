import MatrixMortality.NegativeCertificate
import MatrixMortality.DigitLift
import MatrixMortality.TerminalTile

/-!
# A full dyadic orbit with independent slopes

In the coordinate (x−1)/3 the graph starting at 1 starts at 0.
Tripling and adding one is unchanged, while negative halving now
acts by z ↦ −(z+1)/2. The two rational moves reach every dyadic
rational and nothing else. The matrix test includes the empty bridge.
-/

namespace MatrixMortality.NegativeHalf

open DigitLift
open scoped Matrix

/-- The two maps in the coordinate centred at one. -/
def move : Bool → ℚ → ℚ
  | true, z => 3*z+1
  | false, z => -(z+1)/2

/-- Read a word in matrix order. -/
def point (w : List Bool) : ℚ := w.foldr move 0

private theorem append (b : Bool) (w : List Bool) :
    point (b :: w) = move b (point w) := rfl

private theorem encode {n : ℕ} {x : ℤ} (path : Walk 1 n x) :
    ∃ w, point w = (x-1:ℚ)/3 := by
  induction path with
  | start => exact ⟨[], by norm_num [point]⟩
  | grow _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨true :: w, by rw [append, hw, move]; push_cast; ring⟩
  | half _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨false :: w, by rw [append, hw, move]; push_cast; ring⟩

private theorem clear {z : ℚ} {n : ℕ} {a : ℤ} (rep : 2^n*z = a) : ∃ w, point w = z := by
  induction n generalizing a z with
  | zero =>
    rw [pow_zero, one_mul] at rep
    obtain ⟨_, path⟩ := orbit.mpr (by omega : (3*a+1)%3 = 1)
    obtain ⟨w, hw⟩ := encode path
    exact ⟨w, by rw [hw, rep]; push_cast; ring⟩
  | succ n ih =>
    have next : (2:ℚ)^n*(-2*z-1) = ↑(-a-2^n) := by
      push_cast
      rw [← rep, pow_succ]
      ring
    obtain ⟨w, hw⟩ := ih next
    exact ⟨false :: w, by rw [append, hw, move]; ring⟩

/-- No guard remains: the exact unrestricted rational orbit is ℤ[1/2]. -/
theorem dyadic {z : ℚ} : (∃ w, point w = z) ↔ Dyadic z := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w with
    | nil => exact ⟨0, 0, by norm_num [point]⟩
    | cons b w ih =>
      obtain ⟨n, a, rep⟩ := ih
      rw [append]
      cases b with
      | true =>
        refine ⟨n, 3*a+2^n, ?_⟩
        rw [move]
        push_cast
        rw [← rep]
        ring
      | false =>
        refine ⟨n+1, -a-2^n, ?_⟩
        rw [move, pow_succ]
        push_cast
        rw [← rep]
        ring
  · rintro ⟨n, a, rep⟩
    exact clear rep

/-- Integer representatives of the two projective letters. -/
def pair (R : Type) [Ring R] : Bool → Square (Fin 2) R
  | true => !![3,1; 0,1]
  | false => !![-1,-1; 0,2]

/-- The separator has bottom row (b,−a) and top row zero. -/
def triple (a b : ℤ) : Option Bool → Square (Fin 2) ℤ :=
  separatedGenerator (Matrix.vecMulVec ![0,1] ![b,-a]) (pair ℤ)

private theorem form (w : List Bool) :
    ∃ c : ℚ, c ≠ 0 ∧ wordProduct (pair ℚ) w =
      !![c,2^w.count false*point w; 0,2^w.count false] := by
  induction w with
  | nil =>
    refine ⟨1, one_ne_zero, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [point]
  | cons b w ih =>
    obtain ⟨c, nz, eq⟩ := ih
    rw [wordProduct_cons, eq, append]
    cases b with
    | false =>
      refine ⟨-c, neg_ne_zero.mpr nz, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pair, move, pow_succ] <;> ring
    | true =>
      refine ⟨3*c, mul_ne_zero (by norm_num) nz, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pair, move]
      ring

/-- The extra word sends infinity to zero and the prescribed pole to infinity. -/
def gate (d pole : ℚ) : Square (Fin 2) ℚ := !![0,d; 1,-pole]

/-- A single crossing closes to a projective identity exactly at the dyadic poles.
Both affine letters can be required to occur. -/
theorem turn {d pole : ℚ} (nz : d ≠ 0) :
    (∃ w, true ∈ w ∧ false ∈ w ∧ ∃ t : ℚ, t ≠ 0 ∧
      (gate d pole * wordProduct (pair ℚ) w)^2 = t • (1 : Square (Fin 2) ℚ)) ↔ Dyadic pole := by
  constructor
  · rintro ⟨w, _, _, t, _, eq⟩
    obtain ⟨c, _, shape⟩ := form w
    apply dyadic.mp
    refine ⟨w, ?_⟩
    rw [shape, gate, pow_two, Matrix.mul_fin_two, Matrix.mul_fin_two] at eq
    have corner := congrArg (fun M => M 0 1) eq
    simp only [Matrix.smul_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      smul_zero, zero_mul, mul_zero, zero_add, one_mul, neg_mul, ← sub_eq_add_neg] at corner
    have power : (2:ℚ)^w.count false ≠ 0 := by positivity
    have cancel : 2^w.count false*point w-pole*2^w.count false = 0 :=
      (mul_eq_zero.mp corner).resolve_left (mul_ne_zero nz power)
    exact mul_left_cancel₀ power ((sub_eq_zero.mp cancel).trans (mul_comm _ _))
  · intro ready
    obtain ⟨w, hit⟩ := dyadic.mpr ready
    have loop : point (w ++ [false,false,true]) = pole := by
      unfold point
      rw [List.foldr_append, show [false,false,true].foldr move 0 = 0 by norm_num [move]]
      exact hit
    let v := w ++ [false,false,true]
    obtain ⟨c, live, eq⟩ := form v
    refine ⟨v, by simp [v], by simp [v], d*2^v.count false*c,
      mul_ne_zero (mul_ne_zero nz (by positivity)) live, ?_⟩
    have flip : gate d pole * wordProduct (pair ℚ) v = !![0,d*2^v.count false; c,0] := by
      rw [eq, show point v = pole from loop]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gate]
      ring
    rw [flip, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]

private theorem action (w : List Bool) :
    wordProduct (pair ℚ) w *ᵥ ![0,1] = ((2:ℚ)^w.count false) • ![point w,1] := by
  obtain ⟨_, _, eq⟩ := form w
  rw [eq]
  ext i
  fin_cases i <;> simp

private theorem cast (a b : ℤ) :
    castMatrix ∘ triple a b = separatedGenerator
      (Matrix.vecMulVec ![0,1] ![(b:ℚ),-a]) (pair ℚ) := by
  funext label
  rcases label with _ | (_ | _) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [triple, castMatrix, separatedGenerator, pair, Matrix.vecMulVec]

private theorem middle (a b : ℤ) (w : List Bool) :
    bridgeScalar ![0,1] ![(b:ℚ),-a] (wordProduct (pair ℚ) w) = 0 ↔ b * point w = a := by
  rw [bridgeScalar, action]
  have nz : (2:ℚ)^w.count false ≠ 0 := by positivity
  have pay : ![(b:ℚ),-a] ⬝ᵥ ((2:ℚ)^w.count false) • ![point w,1] =
      (2:ℚ)^w.count false * (b * point w - a) := by
    simp [dotProduct, Fin.sum_univ_succ]
    ring
  rw [pay, mul_eq_zero_iff_left nz, sub_eq_zero]

/-- An integer three-matrix instance is mortal exactly when its target
equation can be solved with a power of two as denominator. -/
theorem mortality (a b : ℤ) :
    IsMortal (triple a b) ↔ ∃ n : ℕ, b ∣ 2^n*a := by
  rw [← isMortal_cast_iff, cast, mortal_adjoin_outer_iff]
  simp only [middle]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨n, z, rep⟩ := dyadic.mp (show ∃ v, point v = point w from ⟨w, rfl⟩)
    refine ⟨n, z, ?_⟩
    have eq : (2:ℚ)^n*a = b*z := by rw [← rep, ← hw]; ring
    exact_mod_cast eq
  · rintro ⟨n, z, eq⟩
    have lift : (2:ℚ)^n*a = b*z := by exact_mod_cast eq
    obtain ⟨w, hw⟩ := dyadic.mpr (show Dyadic ((z:ℚ)/2^n) from ⟨n, z, by field_simp⟩)
    exact ⟨w, by rw [hw, ← mul_div_assoc, ← lift]; field_simp⟩

private theorem strip {a b n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : b ∣ 2^n*a) :
    b ∣ 2^(b.factorization 2)*a := by
  rw [← Nat.factorization_le_iff_dvd hb (by positivity), Nat.factorization_mul (by positivity) ha,
    Nat.factorization_pow, Nat.prime_two.factorization] at h ⊢
  intro p
  by_cases hp : p = 2
  · subst p
    simp
  · simpa [Finsupp.single_apply, hp, Ne.symm hp] using h p

/-- The power of two already dividing the denominator suffices. -/
theorem test (a b : ℤ) :
    IsMortal (triple a b) ↔ b ∣ 2^(b.natAbs.factorization 2)*a := by
  rw [mortality]
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨n, h⟩
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb, ha] at h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow] at h ⊢
  exact strip (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb) h

end MatrixMortality.NegativeHalf
