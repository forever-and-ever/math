import Planar.RelaySplice

/-!
# Two-sided carries for a rational radix

At a cut the prefix bounds the primes in the residual denominator
by powers of the numerator of the radix. The suffix allows only
powers of its denominator. After clearing the fixed coefficients,
Bézout eliminates both powers at once.
-/

namespace Planar.Relay.Lattice

/-- Fixed denominator certificate. -/
def Clears (h : ℤ) (x : ℚ) := ∃ n : ℤ, h*x = (n:ℚ)

variable {h a b : ℤ} {x y r : ℚ} {A : Set ℚ}

theorem Clears.scale (p : Clears h x) (a : ℤ) : Clears (h*a) x := by
  obtain ⟨n,hx⟩ := p
  exact ⟨n*a,by push_cast; rw [← hx]; ring⟩

theorem Clears.join (p : Clears (h*a) x) (q : Clears (h*b) x)
    (co : IsCoprime a b) : Clears h x := by
  obtain ⟨m,hm⟩ := p
  obtain ⟨n,hn⟩ := q
  obtain ⟨u,v,eq⟩ := co
  have unit : (u:ℚ)*a+v*b = 1 := by exact_mod_cast eq
  refine ⟨u*m+v*n,?_⟩
  push_cast at hm hn ⊢
  rw [← hm,← hn]
  linear_combination -(h*x)*unit

theorem common (finite : A.Finite) : ∃ h : ℤ, h ≠ 0 ∧ ∀ x ∈ A, Clears h x := by
  induction A, finite using Set.Finite.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨h,ne,pay⟩ := ih
    have cost : Clears (a.den : ℤ) a := ⟨a.num,by simp⟩
    refine ⟨h*a.den,mul_ne_zero ne (by exact_mod_cast a.den_ne_zero),?_⟩
    intro x mem
    rcases Set.mem_insert_iff.mp mem with rfl|old
    · rw [mul_comm]
      exact cost.scale _
    · exact (pay x old).scale _

theorem Clears.forward (p : Clears (h*a) (x+r*y)) (d : Clears h x) :
    Clears (h*(a*r.num)) y := by
  obtain ⟨n,eq⟩ := p
  obtain ⟨j,cost⟩ := d.scale a
  refine ⟨(n-j)*r.den,?_⟩
  push_cast at eq cost ⊢
  rw [← r.den_mul_eq_num,← eq,← cost]
  ring

theorem Clears.backward (p : Clears (h*a) y) (d : Clears h x) (r : ℚ) :
    Clears (h*(a*r.den)) (x+r*y) := by
  obtain ⟨n,eq⟩ := p
  obtain ⟨j,cost⟩ := d.scale a
  refine ⟨j*r.den+n*r.num,?_⟩
  push_cast at eq cost ⊢
  rw [← r.den_mul_eq_num,← eq,← cost]
  ring

/-- Linear paths from a whole sum towards a suffix. -/
inductive Chain (r : ℚ) (A : Set ℚ) : ℚ → ℚ → Prop where
  | nil (x : ℚ) : Chain r A x x
  | step {d x y : ℚ} (hd : d ∈ A) (tail : Chain r A x y) : Chain r A (d+r*x) y

variable {z : ℚ}

theorem Chain.join (p : Chain r A x y) (q : Chain r A y z) : Chain r A x z := by
  induction p with
  | nil => exact q
  | step d _ ih => exact .step d (ih q)

theorem Chain.front (p : Chain r A x y) (fees : ∀ x ∈ A, Clears h x)
    (cost : Clears (h*a) x) : ∃ i : ℕ, Clears (h*(a*r.num^i)) y := by
  induction p generalizing a with
  | nil => exact ⟨0,by rwa [pow_zero,mul_one]⟩
  | step d _ ih =>
    obtain ⟨i,paid⟩ := ih (cost.forward (fees _ d))
    exact ⟨i+1,by rw [pow_succ',← mul_assoc a]; exact paid⟩

theorem Chain.back (p : Chain r A x y) (fees : ∀ x ∈ A, Clears h x)
    (cost : Clears h y) : ∃ i : ℕ, Clears (h*(r.den:ℤ)^i) x := by
  induction p with
  | nil => exact ⟨0,by rwa [pow_zero,mul_one]⟩
  | step d _ ih =>
    obtain ⟨i,paid⟩ := ih cost
    exact ⟨i+1,by rw [pow_succ]; exact paid.backward (fees _ d) r⟩

theorem middle (left : Chain r A x y) (right : Chain r A y z)
    (fees : ∀ x ∈ A, Clears h x) (first : Clears h x) (last : Clears h z) : Clears h y := by
  obtain ⟨i,a⟩ := left.front fees (first.scale 1)
  obtain ⟨j,b⟩ := right.back fees last
  have co : IsCoprime r.num (r.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
  rw [one_mul] at a
  exact a.join b co.pow

end Planar.Relay.Lattice
