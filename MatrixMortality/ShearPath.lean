import MatrixMortality.ShearTurn
import Mathlib.FieldTheory.Finite.Basic

/-!
# Opposite shears from divisors of two linear forms

For upper step 1 and lower step −p/q a path alternates multiples of the two
shears. Changing the sign of the first coordinate at every upper move makes
the translation in the return strictly negative. A divisor from each required
residue class of qh+1 and q+h supplies such a path. At numerator four two
trace −2 blocks yield inverse words for every admissible denominator.
-/

namespace MatrixMortality.ShearPath

open CongruenceBlindOrbit
open ShearTurn (Spelt)
open scoped Matrix

local notation "Plate" => Square₂ ℚ
local notation "U" => upperShear
local notation "L" => lowerShear

variable {p q r s u v h : ℕ} {S : Submonoid Plate}

/-- At mark (r,s) the column is proportional to (r,−ps/q). -/
inductive Path (p q : ℕ) : ℕ → ℕ → Prop where
  | start (h : ℕ) (pos : 0 < h) : Path p q 1 h
  | step {r s u v : ℕ} (prev : Path p q r s) (pos : 0 < u)
      (up : p*s ∣ q*r + u) (down : u ∣ q*s + v) : Path p q u v

/-- Every invertible residue modulo m occurs among the positive divisors of n. -/
def Full (m n : ℕ) : Prop :=
  ∀ x : ZMod m, IsUnit x → ∃ a : ℕ, 0 < a ∧ a ∣ n ∧ (a : ZMod m) = x

private theorem gap {x : ZMod (p*h)} (same : (r : ZMod (p*h)) = x)
    (next : (u : ZMod (p*h)) = -q*x) : p*h ∣ q*r + u := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [same, next]
  ring

private theorem laps (hh : 0 < h) (unit : q.Coprime (p*h))
    (left : Full (p*h) (q*h+1)) (right : Full (p*h) (q+h)) (j : ℕ) :
    ∃ r : ℕ, Path p q r h ∧ (r : ZMod (p*h)) = (-q : ZMod (p*h))^(2*j) := by
  have uq := ((ZMod.isUnit_iff_coprime q (p*h)).mpr unit).neg
  induction j with
  | zero => exact ⟨1, .start h hh, by simp⟩
  | succ j ih =>
    obtain ⟨r, prev, same⟩ := ih
    obtain ⟨a, pa, da, ha⟩ := left _ (uq.pow (2*j+1))
    obtain ⟨b, pb, db, hb⟩ := right _ (uq.pow (2*j.succ))
    have first : Path p q a 1 :=
      .step prev pa (gap same (by rw [ha, pow_succ'])) da
    have second : p*1 ∣ q*a+b := by
      rw [mul_one]
      exact dvd_trans (dvd_mul_right p h) (gap ha (by
        rw [hb, show 2*j.succ = 2*j+1+1 by omega, pow_succ']))
    exact ⟨b, .step first pb second (by simpa using db), hb⟩

theorem circuit (hp : 0 < p) (hh : 0 < h) (unit : q.Coprime (p*h))
    (left : Full (p*h) (q*h+1)) (right : Full (p*h) (q+h)) : Path p q 1 0 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.totient_pos.mpr (Nat.mul_pos hp hh)).ne'
  obtain ⟨r, prev, same⟩ := laps hh unit left right j
  have uq := ((ZMod.isUnit_iff_coprime q (p*h)).mpr unit).neg
  obtain ⟨a, pa, da, ha⟩ := left _ (uq.pow (2*j+1))
  have first : Path p q a 1 :=
    .step prev pa (gap same (by rw [ha, pow_succ'])) da
  have period : (-q : ZMod (p*h))^(p*h).totient = 1 := by
    obtain ⟨w, hw⟩ := uq
    rw [← hw, ← Units.val_pow_eq_pow_val, ZMod.pow_totient]
    rfl
  have last : p*1 ∣ q*a+1 := by
    rw [mul_one]
    refine dvd_trans (dvd_mul_right p h) (gap ha ?_)
    rw [Nat.cast_one, ← pow_succ', show 2*j+1+1 = (p*h).totient*2 by omega, pow_mul, period,
      one_pow]
  exact .step first Nat.one_pos last (one_dvd _)

private theorem lower (step : L (-(p : ℚ)/q) ∈ S) (n : ℕ) :
    L (n * (-(p : ℚ)/q)) ∈ S := by
  rw [← lowerShear_pow]
  exact S.pow_mem step n

private theorem upper (step : U (1 : ℚ) ∈ S) (n : ℕ) : U (n : ℚ) ∈ S := by
  have mem := S.pow_mem step n
  rwa [upperShear_pow, mul_one] at mem

private theorem falls {W : Plate} (det : W.det = 1) {n : ℚ} (pos : 0 < n)
    (old : W 0 0 * W 0 1 ≤ 0) (cross : W 0 0 * (U n * W) 0 0 < 0) :
    (U n * W) 0 0 * (U n * W) 0 1 < 0 := by
  have diff : W 0 0 * (U n * W) 0 1 - (U n * W) 0 0 * W 0 1 = n := by
    rw [Matrix.det_fin_two] at det
    simp [upperShear, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination n * det
  have sq := sq_pos_of_ne_zero (left_ne_zero_of_mul cross.ne)
  refine neg_of_mul_neg_right ?_ sq.le
  have neg := mul_neg_of_neg_of_pos cross (pos.trans_eq diff.symm)
  have weak := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((U n * W) 0 0)) old
  linarith only [neg, weak]

private theorem move (hq : 0 < q) (up : U (1 : ℚ) ∈ S) (down : L (-(p : ℚ)/q) ∈ S)
    (rp : 0 < r) (pos : 0 < u) (hu : p*s ∣ q*r+u) (hd : u ∣ q*s+v) :
    ∃ R, Spelt S R ∧ ∀ (W : Plate) (a : ℚ), a ≠ 0 →
      W 0 0 = a*r → W 1 0 = -(p : ℚ)/q*a*s →
      (R*W) 0 0 = (-a/q)*u ∧ (R*W) 1 0 = -(p : ℚ)/q*(-a/q)*v ∧
      (W.det = 1 → W 0 0 * W 0 1 ≤ 0 → (R*W) 0 0 * (R*W) 0 1 < 0) := by
  have qp : 0 < (q : ℚ) := by exact_mod_cast hq
  obtain ⟨n, hn⟩ := hu
  obtain ⟨m, hm⟩ := hd
  have np : 0 < (n : ℚ) := by
    have nonzero : n ≠ 0 := fun h => (Nat.add_pos_right (q*r) pos).ne'
      (by simpa [h] using hn)
    exact_mod_cast Nat.pos_of_ne_zero nonzero
  have raise : (q : ℚ)*r+u = p*s*n := by exact_mod_cast hn
  have drop : (q : ℚ)*s+v = u*m := by exact_mod_cast hm
  let R := L (m * (-(p : ℚ)/q)) * U (n : ℚ)
  refine ⟨R, (Spelt.lower (lower down m)).mul (Spelt.upper (upper up n)), ?_⟩
  intro W a nz f g
  let Y := U (n : ℚ) * W
  let Z := L (m * (-(p : ℚ)/q)) * Y
  have top : Y 0 0 = (-a/q)*u := by
    unfold Y
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [upperShear, f, g]
    field_simp
    linear_combination raise
  have bottom : Z 1 0 = -(p : ℚ)/q*(-a/q)*v := by
    have fixed : Y 1 0 = W 1 0 := by
      unfold Y
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [upperShear]
    unfold Z
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [lowerShear, top, fixed, g]
    field_simp
    linear_combination -p * drop
  have same (i : Fin 2) : Z 0 i = Y 0 i := by
    unfold Z
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [lowerShear]
  have changeSign : W 0 0 * Y 0 0 < 0 := by
    rw [top, f, show a * r * (-a / q * u) = -(a^2*r*u/q) by ring]
    exact neg_neg_of_pos (by positivity)
  have product : R * W = Z := mul_assoc _ _ _
  rw [product]
  refine ⟨(same 0).trans top, bottom, ?_⟩
  rw [same, same]
  exact fun det sign => falls det np sign changeSign

theorem Path.spell (path : Path p q r s) (hq : 0 < q)
    (up : U (1 : ℚ) ∈ S) (down : L (-(p : ℚ)/q) ∈ S) :
    ∃ (W : Plate) (a : ℚ), Spelt S W ∧ a ≠ 0 ∧ 0 < r ∧
      W 0 0 = a*r ∧ W 1 0 = -(p : ℚ)/q*a*s ∧
      W 0 0 * W 0 1 ≤ 0 ∧ (s = 0 → W 0 0 * W 0 1 < 0) := by
  have qp : 0 < (q : ℚ) := by exact_mod_cast hq
  induction path with
  | start h pos =>
    refine ⟨_, 1, .lower (lower down h), one_ne_zero, Nat.one_pos, ?_⟩
    simp [lowerShear, mul_comm, pos.ne']
  | @step r s u v _ pos hu hd ih =>
    obtain ⟨W, a, spelt, nz, rp, f, g, sign, _⟩ := ih
    obtain ⟨R, paid, eq⟩ := move hq up down rp pos hu hd
    obtain ⟨top, bottom, strict⟩ := eq W a nz f g
    have neg := strict spelt.det sign
    exact ⟨R*W, -a/q, paid.mul spelt, div_ne_zero (neg_ne_zero.mpr nz) qp.ne',
      pos, top, bottom, neg.le, fun _ => neg⟩

private theorem opposite {x : ℚ} (up : U (1 : ℚ) ∈ S)
    (mem : U x ∈ S) (neg : x < 0) : U (-1 : ℚ) ∈ S := by
  have num : x.num < 0 := by
    have h : (x.num : ℚ) < 0 := x.den_mul_eq_num ▸ mul_neg_of_pos_of_neg
      (by exact_mod_cast x.den_pos) neg
    exact_mod_cast h
  have cast : ((-x.num - 1).toNat : ℚ) = -x.num - 1 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -x.num - 1 by omega)
  have word := S.mul_mem (upper up (-x.num - 1).toNat) (S.pow_mem mem x.den)
  rwa [upperShear_pow, x.den_mul_eq_num, upperShear_mul, cast,
    show -(x.num : ℚ) - 1 + x.num = -1 by ring] at word

theorem Path.back (path : Path p q 1 0) (hq : 0 < q)
    (up : U (1 : ℚ) ∈ S) (down : L (-(p : ℚ)/q) ∈ S) : U (-1 : ℚ) ∈ S := by
  obtain ⟨W, _, word, _, _, _, c, _, sign⟩ := path.spell hq up down
  have zero : W 1 0 = 0 := by simpa using c
  have det := word.det
  rw [Matrix.det_fin_two, zero, mul_zero, sub_zero] at det
  have equal : W * ShearTurn.flip W = U (2 * (W 0 0 * W 0 1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperShear, ShearTurn.flip, Matrix.mul_apply, Fin.sum_univ_two, zero, det,
        mul_comm (W 1 1) (W 0 0)]
    ring
  exact opposite up (equal ▸ S.mul_mem word.forward word.reverse)
    (mul_neg_of_pos_of_neg (by decide) (sign rfl))

private def swap (t : ℚ) (nz : t ≠ 0) : Plate →* Plate where
  toFun X := !![X 1 1, X 1 0/t; t*X 0 1, X 0 0]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp
      ring
    · field_simp
      ring
    · ring
    · field_simp
      ring

private theorem pair (hp : 0 < p) (hq : 0 < q)
    (back : ∀ {P : Submonoid Plate}, U (1 : ℚ) ∈ P → L (-(p : ℚ)/q) ∈ P → U (-1 : ℚ) ∈ P)
    (up : U (1 : ℚ) ∈ S) (down : L (-(p : ℚ)/q) ∈ S) :
    U (-1 : ℚ) ∈ S ∧ L ((p : ℚ)/q) ∈ S := by
  let t := -(p : ℚ)/q
  have nz : t ≠ 0 := by
    unfold t
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  let f := swap t nz
  have one : f (U 1) = L t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, swap, upperShear, lowerShear]
  have two : f (L t) = U 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, swap, upperShear, lowerShear, nz]
  have inv : f (U (-1)) = L ((p : ℚ)/q) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, swap, upperShear, lowerShear, t, neg_div]
  have first : U (1 : ℚ) ∈ S.comap f := show f (U 1) ∈ S from one.symm ▸ down
  have second : L t ∈ S.comap f := show f (L t) ∈ S from two.symm ▸ up
  have other : f (U (-1)) ∈ S := back first second
  exact ⟨back up down, inv ▸ other⟩

/-- Both inverses belong to any monoid containing the two forward steps. -/
theorem Path.inverses (path : Path p q 1 0) (hp : 0 < p) (hq : 0 < q)
    (up : U (1 : ℚ) ∈ S) (down : L (-(p : ℚ)/q) ∈ S) :
    U (-1 : ℚ) ∈ S ∧ L ((p : ℚ)/q) ∈ S := by
  exact pair hp hq (fun a b => path.back hq a b) up down

/- At numerator four two different products have trace −2. Removing
the signs lets us take their arbitrary powers by adding parameters. -/
private def blade (x t : ℚ) : Plate :=
  !![1 - 2*t, -x*t; 4*t/x, 1 + 2*t]

private theorem blade_pow {x : ℚ} (nz : x ≠ 0) (t : ℚ) (k : ℕ) :
    blade x t ^ k = blade x (k*t) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blade]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blade, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

private theorem cancel (A B C : Plate) (k : ℕ) :
    A^k * C * B^k = (-A)^k * C * (-B)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step (X Y : Plate) : X^(k+1) * C * Y^(k+1) = X * (X^k * C * Y^k) * Y := by
      rw [pow_succ' X, pow_succ Y]
      simp only [mul_assoc]
    rw [step, step (-A), ih, neg_mul, neg_mul, mul_neg, neg_neg]

/-- Two blocks, each repeated k times, give a negative upper step when q = 4k+1. -/
theorem fourBlock (k : ℕ) (eq : q = 4*k + 1) :
    (L (-4/(q : ℚ)) * U (1 : ℚ)^q)^k * L (-4/(q : ℚ))^(2*k) *
      (U (1 : ℚ) * L (-4/(q : ℚ))^q)^k = U (-2*(k : ℚ)) := by
  have size : (q : ℚ) = 4*(k : ℚ) + 1 := by exact_mod_cast eq
  have nz : (q : ℚ) ≠ 0 := by rw [size]; positivity
  have left : -(L (-4/(q : ℚ)) * U (1 : ℚ)^q) = blade q 1 := by
    rw [upperShear_pow, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blade, lowerShear, upperShear] <;>
      field_simp <;> ring
  have right : -(U (1 : ℚ) * L (-4/(q : ℚ))^q) = blade (-1) (-1) := by
    rw [lowerShear_pow, mul_div_cancel₀ _ nz]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [blade, lowerShear, upperShear, Matrix.mul_apply, Fin.sum_univ_two]
  rw [cancel, left, right, blade_pow nz, blade_pow (by norm_num : (-1 : ℚ) ≠ 0),
    lowerShear_pow, size]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blade, lowerShear, upperShear, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

private theorem fourBack (large : 1 < q) (odd : Odd q)
    (up : U (1 : ℚ) ∈ S) (down : L (-4/(q : ℚ)) ∈ S) : U (-1 : ℚ) ∈ S := by
  have split : q = 4*(q/4) + 1 ∨ 4 ∣ q + 1 := by
    obtain ⟨k, h⟩ := odd
    omega
  rcases split with eq | div
  · have word := S.mul_mem
      (S.mul_mem (S.pow_mem (S.mul_mem down (S.pow_mem up q)) (q/4))
        (S.pow_mem down (2*(q/4)))) (S.pow_mem (S.mul_mem up (S.pow_mem down q)) (q/4))
    have neg : -2*((q/4 : ℕ) : ℚ) < 0 :=
      mul_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast (show 0 < q/4 by omega))
    exact opposite up ((fourBlock _ eq) ▸ word) neg
  · have path : Path 4 q 1 0 :=
      .step (.start 1 Nat.one_pos) Nat.one_pos (by simpa using div) (one_dvd _)
    exact path.back (by omega) up (by simpa using down)

/-- Both opposite shears have forward inverses at numerator four, for every
odd denominator greater than one. -/
theorem four (large : 1 < q) (odd : Odd q)
    (up : U (1 : ℚ) ∈ S) (down : L (-4/(q : ℚ)) ∈ S) :
    U (-1 : ℚ) ∈ S ∧ L (4/(q : ℚ)) ∈ S := by
  have back {P : Submonoid Plate} (a : U (1 : ℚ) ∈ P) (b : L (-((4 : ℕ) : ℚ)/q) ∈ P) :
      U (-1 : ℚ) ∈ P := fourBack large odd a (by simpa using b)
  simpa using pair (p := 4) (q := q) (by decide) (by omega) back up (by simpa using down)

/-- A finite system of marks. Each mark has one selected outgoing move. -/
structure Walk (p q : ℕ) (ι : Type*) where
  /-- First coordinate of each mark. -/
  r : ι → ℕ
  /-- Second coordinate of each mark. -/
  s : ι → ℕ
  /-- Next mark. -/
  next : ι → ι
  /-- Initial mark. -/
  start : ι
  /-- The first column of a pure lower power reaches the initial mark. -/
  entry : r start = 1
  /-- No first coordinate vanishes. -/
  pos (i : ι) : 0 < r i
  /-- The required upper exponent is integral. -/
  up (i : ι) : p * s i ∣ q * r i + r (next i)
  /-- The required lower exponent is integral. -/
  down (i : ι) : r (next i) ∣ q * s i + s (next i)

variable {ι : Type*} (w : Walk p q ι)

private theorem segment (hq : 0 < q) (up : U (1 : ℚ) ∈ S) (down : L (-(p : ℚ)/q) ∈ S)
    (i : ι) (k : ℕ) :
    ∃ R, Spelt S R ∧ ∀ (W : Plate) (a : ℚ), a ≠ 0 →
      W 0 0 = a*w.r i → W 1 0 = -(p : ℚ)/q*a*w.s i →
      let b := (-1/(q : ℚ))^k * a
      (R*W) 0 0 = b*w.r (w.next^[k] i) ∧
      (R*W) 1 0 = -(p : ℚ)/q*b*w.s (w.next^[k] i) := by
  induction k with
  | zero =>
    have word : Spelt S (1 : Plate) :=
      ⟨S.one_mem, (show ShearTurn.flip 1 = 1 by decide).symm ▸ S.one_mem, Matrix.det_one⟩
    refine ⟨1, word, ?_⟩
    intro W a _ f g
    simp [f, g]
  | succ k ih =>
    obtain ⟨R, first, prior⟩ := ih
    let j := w.next^[k] i
    obtain ⟨B, last, act⟩ := move hq up down (w.pos j) (w.pos _) (w.up j) (w.down j)
    refine ⟨B*R, last.mul first, ?_⟩
    intro W a nz f g
    obtain ⟨top, bottom⟩ := prior W a nz f g
    have live : (-1/(q : ℚ))^k * a ≠ 0 := mul_ne_zero (by positivity) nz
    obtain ⟨one, two, _⟩ := act _ _ live top bottom
    dsimp only
    rw [mul_assoc, Function.iterate_succ_apply',
      show (-1/(q : ℚ))^(k+1)*a = -((-1/(q : ℚ))^k*a)/q by rw [pow_succ]; ring]
    exact ⟨one, two⟩

/-- A finite walk gives a forward cycle on a column reached from infinity.
Its eigenvalue is (−1/q)ᵏ with k > 0. -/
theorem Walk.cycle [Finite ι] (w : Walk p q ι) (hq : 0 < q) (up : U (1 : ℚ) ∈ S)
    (down : L (-(p : ℚ)/q) ∈ S) :
    ∃ (F W : Plate) (k : ℕ), Spelt S F ∧ Spelt S W ∧ 0 < k ∧
      ∀ j : Fin 2, (W*F) j 0 = (-1/(q : ℚ))^k * F j 0 := by
  let a (i : ℕ) := w.next^[i] w.start
  obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite a
  have twice : ∃ i k, 0 < k ∧ w.next^[k] (a i) = a i := by
    rcases ne.lt_or_gt with le | le
    · exact ⟨i, j-i, by omega, by
        unfold a
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel le.le]
        exact eq.symm⟩
    · exact ⟨j, i-j, by omega, by
        unfold a
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel le.le]
        exact eq⟩
  obtain ⟨l, k, pos, loop⟩ := twice
  obtain ⟨R, paid, get⟩ := segment w hq up down w.start l
  let V := L (w.s w.start * (-(p : ℚ)/q))
  have init : Spelt S V := .lower (lower down _)
  obtain ⟨f, g⟩ := get V 1 one_ne_zero (by simp [V, lowerShear, w.entry])
    (by simp [V, lowerShear, mul_comm])
  let F := R*V
  obtain ⟨W, haveW, repeatStep⟩ := segment w hq up down (a l) k
  obtain ⟨top, bottom⟩ := repeatStep F ((-1/(q : ℚ))^l * 1) (by positivity) f g
  refine ⟨F, W, k, paid.mul init, haveW, pos, ?_⟩
  rw [loop] at top bottom
  intro j
  fin_cases j
  · change (W*F) 0 0 = _ * (R*V) 0 0
    rw [top, f]
    unfold a
    ring
  · change (W*F) 1 0 = _ * (R*V) 1 0
    rw [bottom, g]
    unfold a
    ring

/-- A nonempty finite family of denominator states. For each requested unit
at s there is some permitted next state t and a representative dividing qs+t. -/
theorem cover [Finite ι] (start : ι) (height : ι → ℕ) (pos : ∀ i, 0 < height i)
    (hq : 0 < q) (clean : ∀ i, q.Coprime (p*height i))
    (supply : ∀ i (x : ZMod (p*height i)), IsUnit x →
      ∃ (j : ι) (u : ℕ), (height i).Coprime (height j) ∧ 0 < u ∧
        u ∣ q*height i + height j ∧ (u : ZMod (p*height i)) = x)
    (up : U (1 : ℚ) ∈ S) (down : L (-(p : ℚ)/q) ∈ S) :
    ∃ (F W : Plate) (k : ℕ), Spelt S F ∧ Spelt S W ∧ 0 < k ∧
      ∀ j : Fin 2, (W*F) j 0 = (-1/(q : ℚ))^k * F j 0 := by
  let := Fintype.ofFinite ι
  let b := Finset.univ.sup height
  have bound (i : ι) : height i ≤ b := Finset.le_sup (Finset.mem_univ i)
  let Mark := {y : ι × Fin (q*b+b+1) //
    0 < y.2.val ∧ y.2.val.Coprime (p * height y.1)}
  let row (y : Mark) := y.val.1
  let num (y : Mark) := y.val.2.val
  have advance (y : Mark) : ∃ z : Mark,
      p * height (row y) ∣ q * num y + num z ∧
      num z ∣ q * height (row y) + height (row z) := by
    let i := row y
    have live := ((ZMod.isUnit_iff_coprime _ _).mpr (clean i)).neg.mul
      ((ZMod.isUnit_iff_coprime (num y) (p*height i)).mpr y.property.2)
    obtain ⟨j, u, alone, pu, du, hu⟩ := supply i _ live
    have cop : u.Coprime (p*height i) :=
      (ZMod.isUnit_iff_coprime _ _).mp (hu.symm ▸ live)
    have free : u.Coprime (height j) := Nat.Coprime.of_dvd_left du
      (Nat.coprime_add_self_left.mpr
        (((Nat.coprime_mul_iff_right.mp (clean j)).2).mul_left alone))
    have endBound : u ≤ q*b+b :=
      (Nat.le_of_dvd (Nat.add_pos_right _ (pos j)) du).trans
        (Nat.add_le_add (Nat.mul_le_mul_left q (bound i)) (bound j))
    let z : Mark := ⟨(j, ⟨u, Nat.lt_succ_of_le endBound⟩),
      pu, (Nat.coprime_mul_iff_right.mp cop).1.mul_right free⟩
    exact ⟨z, gap rfl hu, du⟩
  choose next hu hd using advance
  have one : 1 < q*b+b+1 := by
    have := (pos start).trans_le (bound start)
    omega
  let w : Walk p q Mark := {
    r := num
    s := height ∘ row
    next := next
    start := ⟨(start, ⟨1, one⟩), Nat.one_pos, Nat.coprime_one_left _⟩
    entry := rfl
    pos := fun i => i.property.1
    up := hu
    down := hd
  }
  exact w.cycle hq up down

end MatrixMortality.ShearPath
