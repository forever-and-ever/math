import MatrixMortality.PacketSteering
import Mathlib.RingTheory.Coprime.Basic

/-!
# Divisor ratios with restricted primes

A dense supply of log ratios stays dense in the identity class.
One spare numerator can carry a missing residue without introducing
a new denominator into any of the four shears.

Astra 6.3, elicited by @eternalism_4eva.
-/

namespace MatrixMortality.RestrictedPrimes

open PrimeDepth

section Supply

variable {G : Type*} [Monoid G] [Fintype G]

/-- A block records two prime cutoffs, a log ratio and a residue.
Repeated uses of a class beyond successive cutoffs have disjoint support. -/
theorem neutral (block : ℕ → ℕ → ℝ → G → Prop)
    (append : ∀ {i j k x y a b}, block i j x a → block j k y b → block i k (x+y) (a*b))
    (weaken : ∀ {i u j t a}, i ≤ u → block u j t a → block i j t a)
    (dense : ∀ l h : ℝ, l < h → ∀ i, ∃ g j t, block i j t g ∧ l < t ∧ t < h)
    {e : ℕ} (pos : 0 < e) (period : ∀ g : G, g^e = 1)
    (l h : ℝ) (gap : l < h) (i : ℕ) :
    ∃ j t, block i j t 1 ∧ l < t ∧ t < h := by
  have ep : 0 < (e : ℝ) := by exact_mod_cast pos
  let a := l/e
  let b := h/e
  have many : ∃ g : G, ∀ start : ℕ, ∃ u j t, start ≤ u ∧
      block u j t g ∧ a < t ∧ t < b := by
    by_contra! stop
    choose bound cut using stop
    let n := ∑ g, bound g
    obtain ⟨g,j,t,step,low,high⟩ := dense a b (div_lt_div_of_pos_right gap ep) n
    have large : bound g ≤ n :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
    exact (cut g n j t large step low).not_gt high
  obtain ⟨g,fresh⟩ := many
  have repeated (n : ℕ) (hn : 0 < n) (start : ℕ) :
      ∃ j t, block start j t (g^n) ∧ n*a < t ∧ t < n*b := by
    induction n generalizing start with
    | zero => exact (lt_irrefl _ hn).elim
    | succ n ih =>
      obtain ⟨u,j,t,after,step,low,high⟩ := fresh start
      have first := weaken after step
      cases n with
      | zero => exact ⟨j,t,by simpa using first,by simpa using low,by simpa using high⟩
      | succ n =>
        obtain ⟨k,x,rest,lo,hi⟩ := ih (Nat.succ_pos n) j
        rw [pow_succ', Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
        exact ⟨k,t+x,append first rest, by linarith only [low,lo], by linarith only [high,hi]⟩
  obtain ⟨j,t,step,low,high⟩ := repeated e pos i
  rw [period] at step
  exact ⟨j,t,step,by simpa [a,mul_div_cancel₀ _ ep.ne'] using low,
    by simpa [b,mul_div_cancel₀ _ ep.ne'] using high⟩

end Supply

/-- Remove one upper shear on the right and one lower on the left
to set the bottom right entry to a prescribed value in a residue field. -/
theorem pivot {K : Type*} [Field K] {A B C D : K} (det : A*D-B*C ≠ 0) (s : K) :
    ∃ x y, B-x*A ≠ 0 ∧ D-x*C-y*(B-x*A) = s := by
  have top : ∃ x, B-x*A ≠ 0 := by
    by_cases zero : B = 0
    · have unit : A ≠ 0 := fun h => det (by rw [h,zero]; ring)
      exact ⟨1, by simpa [zero] using unit⟩
    · exact ⟨0, by simpa using zero⟩
  obtain ⟨x,nz⟩ := top
  refine ⟨x,(D-x*C-s)/(B-x*A),nz,?_⟩
  rw [div_mul_cancel₀ _ nz]
  ring

/-- The two lower numerators lose the same auxiliary factor. -/
theorem cancel {A B C D S R H j p : ℤ}
    (det : A*D-B*C = S^2) (cut : p*H = B*R-j*D)
    (free : IsCoprime p S) (set : p ∣ D-S) :
    p ∣ (D-S)*R ∧ p ∣ (A-S)*R-j*C := by
  obtain ⟨u,hu⟩ := set
  have unit : IsCoprime p D := by
    rw [show D = S+p*u by rw [← hu]; ring]
    exact free.add_mul_left_right _
  refine ⟨dvd_mul_of_dvd_left ⟨u,hu⟩ R,unit.dvd_of_dvd_mul_left ⟨C*H-u*S*R,?_⟩⟩
  linear_combination R * det - C * cut - S*R * hu

/-- After cancellation the extra prime occurs only in an upper
numerator. No real sign conditions are needed here. -/
theorem factor {A B C D S R H j p : ℤ}
    (det : A*D-B*C = S^2) (cut : p*H = B*R-j*D)
    (free : IsCoprime p S) (set : p ∣ D-S)
    (s : S ≠ 0) (r : R ≠ 0) (h : H ≠ 0) (prime : p ≠ 0) :
    ∃ u v : ℤ, ∀ x y : ℚ,
      upper ((j : ℚ)/R) (lower ((u : ℚ)/H)
        (upper ((p : ℚ)*H/(R*S : ℚ)) (lower ((v : ℚ)/H) (x,y)))) =
        ((A*x+B*y)/S,(C*x+D*y)/S) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := cancel det cut free set
  have hp : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr prime
  have hs : (S : ℚ) ≠ 0 := Int.cast_ne_zero.mpr s
  have hr : (R : ℚ) ≠ 0 := Int.cast_ne_zero.mpr r
  have hh : (H : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h
  have left : ((D : ℚ)-S)*R/(p*H) = (u : ℚ)/H := by
    rw [show ((D : ℚ)-S)*R = p*u by exact_mod_cast hu, mul_div_mul_left _ _ hp]
  have right : (((A : ℚ)-S)*R-j*C)/(p*H) = (v : ℚ)/H := by
    rw [show ((A : ℚ)-S)*R-j*C = p*v by exact_mod_cast hv, mul_div_mul_left _ _ hp]
  refine ⟨u,v,fun x y => ?_⟩
  rw [← left, ← right]
  exact DivisorRatios.factor x y (by exact_mod_cast det) (by exact_mod_cast cut)
    hs hr (mul_ne_zero hp hh)

/-- The negative lower sign permits a real half turn, so the positive
lift of the prescribed matrix can be kept at both signs. -/
theorem halfTurn {K : Type*} [Field K] (z : K × K) :
    let pair := fun w => lower (-1 : K) (upper 1 w)
    pair (pair (pair z)) = -z := by
  refine Prod.ext ?_ ?_
  · simp only [lower, upper, Prod.fst_neg]
    ring
  · simp only [lower, upper, Prod.snd_neg]
    ring

section Four

/-- The labels from two, for even and odd parameters respectively. -/
def labels (odd : Bool) : List (Fin 4 × Fin 4) :=
  if odd then [(2,1),(0,3),(3,0),(1,2),(3,3),(1,1),(1,3),(3,1)]
  else [(2,1),(3,2),(1,3),(0,1),(1,0),(1,1)]

/-- A turn for coefficient n²+1. When n is odd and a is even,
one lift bit determines the half of a modulo four. -/
def turn (odd lift : Bool) (v : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  let (a,b) := v
  if odd then
    if a.val % 2 = 0 then
      let t := a/2 + (if lift then 2 else 0)
      (t+b,t)
    else (a+2*b,a)
  else (a+b,a)

/-- Both lift choices stay in the list. Every label after the first
has a predecessor earlier in that same list. -/
theorem fromTwo :
    ∀ odd : Bool, let xs := labels odd
    xs.head? = some (2,1) ∧
    (∀ v ∈ xs, ∀ bit : Bool, turn odd bit v ∈ xs) ∧
    (∀ i : Fin xs.length, i.val ≠ 0 → ∃ j : Fin i.val, ∃ bit : Bool,
      turn odd bit (xs.get (j.castLT (j.isLt.trans i.isLt))) = xs.get i) := by
  decide

end Four

end MatrixMortality.RestrictedPrimes
