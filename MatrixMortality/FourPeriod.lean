import Mathlib.FieldTheory.Finite.Basic
import MatrixMortality.TorsionFold

/-!
# A dyadic subalphabet in the order-four fold

The two orders of the affine letters double about different centers.
Their interval contains a satellite of infinity whose binary address
is purely periodic, not just eventually periodic.
-/

namespace MatrixMortality.TorsionFold

open scoped Matrix
local notation "Plate" => CongruenceBlindOrbit.Square₂ ℚ

/-- Dilation of multiplier two about p. -/
def twice (p : ℚ) : Plate := !![2,-p; 0,1]

/-- Dilation through n binary places about the prescribed center. -/
def stretch (n : ℕ) (h : ℚ) : Plate := !![2^n,(1-2^n)*h; 0,1]

/-- A block read as one binary integer. -/
def tile (p q : ℚ) (n k : ℕ) : Plate :=
  !![2^n,(1-2^n)*p+k*(p-q); 0,1]

/-- Every in-range address has a positive spelling. -/
theorem tiles {M : Submonoid Plate} {p q : ℚ}
    (left : twice p ∈ M) (right : twice q ∈ M) (n k : ℕ) (bound : k < 2^n) :
    tile p q n k ∈ M := by
  induction n generalizing k with
  | zero =>
    have eq : k = 0 := by simpa using bound
    rw [eq,show tile p q 0 0 = 1 by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [tile]]
    exact M.one_mem
  | succ n ih =>
    rw [pow_succ] at bound
    have mem := ih (k/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have eq : (k : ℚ) = 2 * (↑(k/2 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : k = 2 * (k/2))
      have product : tile p q (n+1) k = twice p * tile p q n (k/2) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [tile, twice, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, eq] <;> ring
      exact product ▸ M.mul_mem left mem
    · have eq : (k : ℚ) = 2 * (↑(k/2 : ℕ) : ℚ) + 1 := by
        exact_mod_cast (by omega : k = 2 * (k/2) + 1)
      have product : tile p q (n+1) k = twice q * tile p q n (k/2) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [tile, twice, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, eq] <;> ring
      exact product ▸ M.mul_mem right mem

/-- An odd denominator suffices even at the endpoints of the interval. -/
theorem periodic {M : Submonoid Plate} {p q h : ℚ}
    (left : twice p ∈ M) (right : twice q ∈ M)
    {d t : ℕ} (odd : Odd d) (le : t ≤ d)
    (address : d * (p-h) = t * (p-q)) :
    ∃ n : ℕ, 0 < n ∧ stretch n h ∈ M := by
  have pos : 0 < d := by rw [Nat.odd_iff] at odd; omega
  have one : 1 ≤ 2^d.totient := Nat.one_le_two_pow
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' one).mp
    (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)).symm
  have split : 2^d.totient = d*s+1 := by omega
  have cap : s*t < 2^d.totient := by
    rw [split,mul_comm d]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left s le)
  refine ⟨d.totient,Nat.totient_pos.mpr pos,?_⟩
  have power : (2:ℚ)^d.totient = d*s+1 := by exact_mod_cast split
  have action : stretch d.totient h = tile p q d.totient (s*t) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stretch, tile, power]
    linear_combination s * address
  exact action ▸ tiles left right _ _ cap

/-- The chart denominator before cancellation of a possible factor two. -/
def depth (v : ℚ) := v^2 - 2*v + 2

theorem depth_pos (v : ℚ) : 0 < depth v := by
  unfold depth
  nlinarith [sq_nonneg (v-1)]

private theorem odd_scale (v : ℚ) (h : ℤ) :
    ∃ d : ℕ, Odd d ∧ ∃ t : ℤ,
      (d : ℚ) * (v * (v-1-h)) = t * depth v := by
  let a := v.num
  let b := v.den
  have bp : 0 < (b : ℚ) := by exact_mod_cast v.den_pos
  have rep : (a : ℚ) = v*b := (div_eq_iff bp.ne').mp v.num_div_den
  have lift {d : ℤ} (odd : Odd d) (hd : 0 < d) {t : ℤ}
      (prod : (d : ℚ) * (v * (v-1-h)) = t * depth v) :
      ∃ d : ℕ, Odd d ∧ ∃ t : ℤ,
        (d : ℚ) * (v * (v-1-h)) = t * depth v := by
    have re := Int.natAbs_of_nonneg hd.le
    refine ⟨d.natAbs,?_,t,?_⟩
    · rw [Int.odd_iff] at odd
      rw [Nat.odd_iff]
      omega
    · have cast : (d.natAbs : ℚ) = d := by
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) re
      rwa [cast]
  rcases Int.even_or_odd a with even | odd
  · have factor : 2 ∣ a.natAbs := by
      obtain ⟨u,eq⟩ := even
      exact ⟨u.natAbs,by rw [eq,← two_mul,Int.natAbs_mul]; rfl⟩
    obtain ⟨w,hw⟩ := (v.reduced.coprime_dvd_left factor).odd_of_left
    change b = 2*w+1 at hw
    obtain ⟨u,hu⟩ := even
    let d : ℤ := 2*u^2 - 2*u*b + (b:ℤ)^2
    have eq : (2:ℚ) * d = depth v * b^2 := by
      have e : (2:ℚ)*u = v*b := by rw [← rep, hu]; push_cast; ring
      simp only [d, depth]
      push_cast
      linear_combination (2*u+v*b-2*b) * e
    have hd : 0 < (d:ℚ) := by nlinarith [mul_pos (depth_pos v) (sq_pos_of_pos bp)]
    refine lift (d := d) ?_ (by exact_mod_cast hd) (t := u*(a-(1+h)*b)) ?_
    · refine ⟨u^2-u*b+2*(w:ℤ)^2+2*w,?_⟩
      simp only [d,hw]
      push_cast
      ring
    · have e : (2:ℚ)*u = v*b := by rw [← rep,hu]; push_cast; ring
      push_cast
      rw [rep]
      linear_combination (v*(v-1-h)/2)*eq - ((v*b-(1+h)*b)*depth v/2)*e
  · let d : ℤ := a^2 - 2*a*b + 2*(b:ℤ)^2
    have eq : (d : ℚ) = depth v * b^2 := by
      simp only [d, depth]
      push_cast
      rw [rep]
      ring
    have hd : 0 < (d:ℚ) := eq ▸ mul_pos (depth_pos v) (sq_pos_of_pos bp)
    refine lift (d := d) ?_ (by exact_mod_cast hd) (t := a*(a-(1+h)*b)) ?_
    · obtain ⟨u,hu⟩ := odd
      refine ⟨2*u^2+2*u-a*b+(b:ℤ)^2,?_⟩
      simp only [d,hu]
      ring
    · push_cast
      rw [eq,rep]
      ring

/-- A suitable center in the orbit of infinity under the order-four rotation. -/
def satellite (v : ℚ) : ℤ :=
  if 0 < v ∧ v < 1 then -1 else if 2 < v then 1 else 0

private theorem inside (v : ℚ) :
    0 ≤ v * (v-1-satellite v) ∧ v * (v-1-satellite v) ≤ depth v := by
  unfold satellite depth
  split
  · next h =>
      push_cast
      constructor <;> nlinarith [h.2]
  · next h =>
      push Not at h
      split
      · next h₂ =>
          push_cast
          constructor <;> nlinarith
      · next h₂ =>
          push_cast
          rcases le_or_gt v 0 with neg | pos
          · constructor <;> nlinarith
          · constructor <;> nlinarith [h pos]

private theorem locate {v : ℚ} (nz : v ≠ 0) :
    ∃ d t : ℕ, Odd d ∧ t ≤ d ∧
      d * (v-1-(satellite v : ℚ)) = t * (v-1-(1-2/v)) := by
  obtain ⟨d,odd,t,eq⟩ := odd_scale v (satellite v)
  obtain ⟨lo,hi⟩ := inside v
  have nonneg : 0 ≤ (t : ℚ) := nonneg_of_mul_nonneg_left
    (eq ▸ mul_nonneg (Nat.cast_nonneg d) lo) (depth_pos v)
  have bound : (t : ℚ) ≤ d := le_of_mul_le_mul_right
    (eq ▸ mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg d)) (depth_pos v)
  have lift : (t.toNat : ℚ) = t := by
    have pos : 0 ≤ t := by exact_mod_cast nonneg
    rw [← Int.cast_natCast,Int.toNat_of_nonneg pos]
  refine ⟨d,t.toNat,odd,by exact_mod_cast lift.trans_le bound,?_⟩
  rw [lift]
  unfold depth at eq
  field_simp
  linear_combination eq

/-- A positive product of the original two letters acts by a nontrivial
power of two about the satellite. -/
theorem four_dilation (v : ℚ) (nz : v ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ stretch n (satellite v) ∈ words {four,!![v,1;0,1]} := by
  let A : Plate := !![v,1;0,1]
  let B : Plate := !![2/v,-1;0,1]
  let M := words {A,B,four*four}
  have a : A ∈ M := letter (by simp)
  have b : B ∈ M := letter (by simp)
  have left : twice (v-1) = A*B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,B,twice,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp
    ring
  have right : twice (1-2/v) = B*A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,B,twice,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp
    ring
  obtain ⟨d,t,odd,le,address⟩ := locate nz
  obtain ⟨n,pos,mem⟩ := periodic (M := M)
    (left ▸ M.mul_mem a b) (right ▸ M.mul_mem b a) odd le address
  exact ⟨n,pos,(four_fold v nz _).mpr (.inl mem)⟩

end MatrixMortality.TorsionFold
