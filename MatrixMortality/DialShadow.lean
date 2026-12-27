import MatrixMortality.ClockToll
import Mathlib.Data.Nat.GCD.Basic

/-!
# Four neighbors of a register center

The first pulse gives a square of a height. Its residue factors through
the incoming gap and the displacement of the next pole. At a good prime
the two factors see only the four neighboring centers.
-/

namespace MatrixMortality.DialShadow

open ClockLoss

section Local

variable {K R : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {N : AbsoluteValue K R} (ultra : IsNonarchimedean N)

include ultra

/-- At the middle seed, bound the squared height in terms of the previous
seed after its connector, the two period centers, and the following seed. -/
theorem neighbors {a b c d e f g h x y z r s t u θ η μ J : K}
    (first : Bridge N a b c d) (second : Bridge N e f g h)
    (out : y*c = a) (door : t*c = -d) (cost : r*c^2 = b*c-a*d)
    (leave : z*g = e) (pole : u*g = -h) (price : s*g^2 = f*g-e*h)
    (pass : r = (x-θ)*J) (rate : N μ = 1) (fire : u = η + μ*J) :
    (max (N y) 1)^2 ≤ max (N x) (N θ) * max (max (N z) 1) (N η) := by
  have before := (ClockToll.pulse ultra first out door cost).2
  have after := (ClockToll.pulse ultra second leave pole price).1
  have gap : N (x-θ) ≤ max (N x) (N θ) := by
    simpa only [sub_eq_add_neg, N.map_neg] using ultra x (-θ)
  have scale : N J = N (u + -η) := by
    rw [fire, add_comm η, add_assoc, add_neg_cancel, add_zero, N.map_mul, rate, one_mul]
  have offset : N J ≤ max (max (N z) 1) (N η) := by
    rw [scale]
    exact (ultra _ _).trans (by rw [N.map_neg]; exact max_le_max after le_rfl)
  rw [← before, pass, N.map_mul]
  exact mul_le_mul gap offset (N.nonneg _) ((N.nonneg _).trans (le_max_left _ _))

end Local

private theorem larger {a b x : ℕ} (ha : a^4 < x) (hb : b^4 < x) :
    max a b ^ 4 < x := by
  rcases max_choice a b with l | r
  · exact l.symm ▸ ha
  · exact r.symm ▸ hb

private theorem paired {k a b : ℕ} (hk : 0 < k) {x : ℕ} (d : x ∣ a*b) (part : x ∣ k) :
    x ≤ k.gcd a * k.gcd b := by
  obtain ⟨r, s, u, v, eq⟩ := Nat.dvd_mul.mp d
  have left : r ∣ k := (dvd_mul_right r s).trans (eq.symm ▸ part)
  have right : s ∣ k := (dvd_mul_left s r).trans (eq.symm ▸ part)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hk)
    (Nat.gcd_pos_of_pos_left _ hk)) (eq ▸ Nat.mul_dvd_mul (Nat.dvd_gcd left u)
      (Nat.dvd_gcd right v))

/-- Four overlaps of size below the fourth root cannot cover a denominator. -/
theorem uncovered {k a b c d : ℕ} (hk : 0 < k)
    (ha : k.gcd a ^ 4 < k) (hb : k.gcd b ^ 4 < k)
    (hc : k.gcd c ^ 4 < k) (hd : k.gcd d ^ 4 < k) : ¬ k ∣ a*b*(c*d) := by
  intro cover
  obtain ⟨x, y, u, v, rfl⟩ := Nat.dvd_mul.mp cover
  have h := Nat.mul_le_mul (paired hk u (dvd_mul_right _ _)) (paired hk v (dvd_mul_left _ _))
  let z := max (max ((x*y).gcd a) ((x*y).gcd b)) (max ((x*y).gcd c) ((x*y).gcd d))
  have top : z^4 < x*y := larger (larger ha hb) (larger hc hd)
  have ab : max ((x*y).gcd a) ((x*y).gcd b) ≤ z := le_max_left _ _
  have cd : max ((x*y).gcd c) ((x*y).gcd d) ≤ z := le_max_right _ _
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul (max_le_iff.mp ab).1 (max_le_iff.mp ab).2)
    (Nat.mul_le_mul (max_le_iff.mp cd).1 (max_le_iff.mp cd).2)
  exact top.not_ge (h.trans (bound.trans_eq (by ring)))

/-- A short relation has one of three shapes. The bounds compensate
for the different sizes of the two return rates at infinity. -/
def Short (k v u : ℤ) : Prop :=
  (v = 1 ∧ -(k+1) ≤ 4*u ∧ 4*u ≤ k-4) ∨
  (v = 2 ∧ (-16 ≤ 4*u ∨ -(k+1) ≤ 4*u) ∧ (u ≤ 0 ∨ 4*u ≤ k-9)) ∨
  (v = 3 ∧ 11 ≤ k ∧ -3 ≤ u ∧ u ≤ -1)

/-- If q^d and q^k g equal one, a short q^u g^v equals one too. -/
theorem exponents {d k : ℤ} (hk : 7 ≤ k) (hd : 1 ≤ d) (bound : d ≤ k) :
    ∃ v u : ℤ, d ∣ u-k*v ∧ Short k v u := by
  let L := (k+1)/4
  by_cases small : d ≤ L + k/4
  · let u := (k+L)%d-L
    have lower := Int.emod_nonneg (k+L) (by omega : d ≠ 0)
    have upper := Int.emod_lt_of_pos (k+L) (by omega : 0 < d)
    refine ⟨1, u, ⟨-((k+L)/d), ?_⟩, Or.inl ⟨rfl, ?_⟩⟩
    · dsimp [u]
      rw [Int.emod_def]
      ring
    · unfold u
      unfold L at small lower upper ⊢
      omega
  by_cases first : 4*(k-d) ≤ k-4
  · refine ⟨1, k-d, ⟨-1, by ring⟩, Or.inl ⟨rfl, ?_⟩⟩
    omega
  by_cases second : -(k+1) ≤ 4*(k-2*d)
  · refine ⟨1, k-2*d, ⟨-2, by ring⟩, Or.inl ⟨rfl, second, ?_⟩⟩
    unfold L at small
    omega
  by_cases doubled : Short k 2 (2*k-3*d)
  · exact ⟨2, 2*k-3*d, ⟨-3, by ring⟩, doubled⟩
  refine ⟨3, 3*k-4*d, ⟨-4, by ring⟩, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
  unfold Short at doubled
  omega

end MatrixMortality.DialShadow
