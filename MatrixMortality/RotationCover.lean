import MatrixMortality.PrimeCylinder
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
# A joint cover with no full digit prime

If generic inverse trajectories approach one joint limit set and every
open part of that set can be blown back up, a clopen forward-invariant
region covered by long words is the whole space. The second factor is
allowed to move in a minimal system at the same time.

Astra 6.3, elicited by @eternalism_4eva.
-/

namespace MatrixMortality.RotationCover

open Set

variable {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space X]

/-- X carries all the contracting coordinates together, Y the remaining
coordinates over one bounded orbit. The limit set L need not be a product. -/
theorem fill (left : W → Equiv.Perm X) (right : W → Equiv.Perm Y)
    (depth : W → ℕ) (long : ∀ n, ∃ w, n ≤ depth w)
    {L D : Set X} (generic : Dense D)
    (attract : ∀ x ∈ D, ∀ U : Set X, IsOpen U → L ⊆ U →
      ∃ n, ∀ w, n ≤ depth w → (left w).symm x ∈ U)
    (retain : ∀ w, ∀ x ∈ L, (left w).symm x ∈ L)
    (expand : ∀ U : Set X, IsOpen U → (U ∩ L).Nonempty →
      ∃ w, ∀ x ∈ L, (left w).symm x ∈ U)
    (minimal : ∀ y, DenseRange (fun w => right w y))
    {K : Set (X × Y)} (inside : IsOpen K) (closed : IsClosed K) (somePoint : K.Nonempty)
    (forward : ∀ w x y, (x,y) ∈ K → (left w x, right w y) ∈ K)
    (cover : ∀ n x y, (x,y) ∈ K →
      ∃ w, n ≤ depth w ∧ ((left w).symm x, (right w).symm y) ∈ K) :
    K = univ := by
  obtain ⟨⟨x₀,y₀⟩,h₀⟩ := somePoint
  obtain ⟨U,_,ou,_,hx,hy,box⟩ := isOpen_prod_iff.mp inside x₀ y₀ h₀
  obtain ⟨x,xd,xu⟩ := generic.exists_mem_open ou ⟨x₀,hx⟩
  have touch : ∃ x ∈ L, ∃ y, (x,y) ∈ K := by
    by_contra none
    have avoid : L ⊆ (Prod.fst '' K)ᶜ := by
      rintro z hz ⟨⟨a,b⟩,hab,rfl⟩
      exact none ⟨a,hz,b,hab⟩
    have openGap := (closed.isCompact.image continuous_fst).isClosed.isOpen_compl
    obtain ⟨n,hn⟩ := attract x xd _ openGap avoid
    obtain ⟨w,hw,hback⟩ := cover n x y₀ (box ⟨xu,hy⟩)
    exact hn w hw ⟨_, hback, rfl⟩
  obtain ⟨a,ha,b,hb⟩ := touch
  obtain ⟨V,_,ov,_,av,bv,rect⟩ := isOpen_prod_iff.mp inside a b hb
  obtain ⟨u,hu⟩ := expand V ov ⟨a,av,ha⟩
  have sheet (z : X) (hz : z ∈ L) : (z,right u b) ∈ K := by
    have image := forward u _ b (rect ⟨hu z hz,bv⟩)
    rwa [Equiv.apply_symm_apply] at image
  have cylinder (z : X) (hz : z ∈ L) (y : Y) : (z,y) ∈ K := by
    have fibre : IsClosed {t : Y | (z,t) ∈ K} :=
      closed.preimage (continuous_const.prodMk continuous_id)
    refine closure_minimal ?_ fibre (minimal (right u b) y)
    rintro _ ⟨w,rfl⟩
    have image := forward w _ _ (sheet _ (retain w z hz))
    rwa [Equiv.apply_symm_apply] at image
  have uniform : L ⊆ (Prod.fst '' Kᶜ)ᶜ := by
    rintro _ hz ⟨⟨z,y⟩,bad,rfl⟩
    exact bad (cylinder z hz y)
  have openTube :=
    (inside.isClosed_compl.isCompact.image continuous_fst).isClosed.isOpen_compl
  refine eq_univ_of_forall ?_
  rintro ⟨z,y⟩
  have fibre : IsClosed {t : X | (t,y) ∈ K} :=
    closed.preimage (continuous_id.prodMk continuous_const)
  refine closure_minimal ?_ fibre (generic z)
  intro t ht
  obtain ⟨n,hn⟩ := attract t ht _ openTube uniform
  obtain ⟨w,hw⟩ := long n
  have previous : ((left w).symm t,(right w).symm y) ∈ K := by
    by_contra bad
    exact hn w hw ⟨_,bad,rfl⟩
  have reached := forward w _ _ previous
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at reached

/-- If one prime supplies a unique first digit, stripping any common
prefix preserves membership. Dependence on only finitely many digits
then precludes any coupling to the rest of the coordinates. -/
theorem uncouple {I Z : Type*} [Nonempty I] (K : (ℕ → I) → Z → Prop)
    (move : I → Z → Z)
    (strip : ∀ i s z, K (fun j => Nat.casesOn j i s) (move i z) ↔ K s z)
    (n : ℕ) (finite : ∀ s t z, (∀ j < n, s j = t j) → (K s z ↔ K t z))
    (s t : ℕ → I) (z : Z) : K s z ↔ K t z := by
  induction n generalizing s t z with
  | zero => exact finite s t z fun j h => False.elim (Nat.not_lt_zero j h)
  | succ n ih =>
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ih ?_ s t z
    intro a b y agree
    refine (strip i a y).symm.trans (Iff.trans (finite _ _ _ ?_) (strip i b y))
    rintro (_ | j) hj
    · rfl
    · exact agree j (Nat.lt_of_succ_lt_succ hj)

/-- After a common power of two is removed from two successive traces
in order six, exactly four of the six traces are odd. -/
theorem six (a b : ℤ) (prim : a % 2 ≠ 0 ∨ b % 2 ≠ 0) :
    a % 2 + b % 2 + (3*b-3*a) % 2 + (6*b-9*a) % 2 +
      (9*b-18*a) % 2 + (9*b-27*a) % 2 = 4 := by
  omega

/-- Rational upper bounds on the cylinder weights with exponent
log₇ 6, and the largest rows for the small primes. -/
theorem weights :
    let x : ℚ := 53/100
    let y : ℚ := 366/1000
    let z : ℚ := 23/100
    7^11 < (6:ℕ)^12 ∧ 1 < x^12 * 2^11 ∧ 1 < y^12 * 3^11 ∧ 1 < z^12 * 5^11 ∧
    x+x^2+x^3 < 1 ∧ 3*x^2 < 1 ∧ x+x^3+2*x^4 < 1 ∧ 2*x^2+2*x^3 < 1 ∧
    x+x^3+4*x^5 < 1 ∧ 2*x^2+4*x^4 < 1 ∧
    2*y+2*y^2 < 1 ∧ y+3*y^2+2*y^3 < 1 ∧ 4*z+2*z^3 < 1 := by
  norm_num

end MatrixMortality.RotationCover
