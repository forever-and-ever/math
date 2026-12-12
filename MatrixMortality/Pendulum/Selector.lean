import MatrixMortality.Pendulum.Coins

/-!
# One adjustable coefficient in a finite cyclic ring

Given two coefficients, a suitable linear combination with leading
multiplier one generates the same ideal. Only the prime subring needs
to exhaust the finite ring.
-/

namespace MatrixMortality.Echo

section
variable {S : Type} [CommRing S] [Finite S]

/-- Powers of an element of a finite ring eventually generate the same ideal. -/
theorem plateau (x : S) : ∃ n : ℕ, x^(n+1)∣x^n := by
  obtain ⟨i,k,neq,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => x^t)
  rcases lt_or_gt_of_ne neq with lt|gt
  · exact ⟨i,(pow_dvd_pow x (by omega : i+1≤k)).trans (dvd_of_eq eq.symm)⟩
  · exact ⟨k,(pow_dvd_pow x (by omega : k+1≤ i)).trans (dvd_of_eq eq)⟩

private theorem combine_unit (a b : S) (cop : IsCoprime a b) :
    ∃ t : S, IsUnit (a+t*b) := by
  obtain ⟨n,x,h⟩ := plateau a
  let t := 1-a*x
  refine ⟨t,?_⟩
  have rel : IsCoprime a (a+t*b) := by
    rw [show a+t*b=b+a*(1-x*b) by unfold t; ring]
    exact cop.add_mul_left_right _
  have divides : a+t*b ∣ a^(n+1) := by
    refine ⟨a^n,?_⟩
    unfold t
    rw [pow_succ] at h ⊢
    linear_combination -b*h
  exact rel.symm.pow_right.isUnit_of_dvd divides

theorem select_generator (onto : Function.Surjective (fun n : ℕ => (n:S))) (a b : S) :
    ∃ t : S, a+t*b∣a ∧ a+t*b∣b := by
  by_cases empty : b=0
  · exact ⟨0,by simp,by simp [empty]⟩
  obtain ⟨i,hi⟩ := onto a
  obtain ⟨j,hj⟩ := onto b
  have ne : (j:ℤ)≠0 := by
    intro zero
    exact empty (by rw [← hj,show j=0 by omega]; simp)
  let f := Int.castRingHom S
  let x : ℤ := i
  let y : ℤ := j
  let g := gcd x y
  have one : f g*f (x/g)=a := by
    rw [← map_mul,Int.mul_ediv_cancel' (gcd_dvd_left x y)]
    simpa [x,f] using hi
  have two : f g*f (y/g)=b := by
    rw [← map_mul,Int.mul_ediv_cancel' (gcd_dvd_right x y)]
    simpa [y,f] using hj
  obtain ⟨t,unit⟩ := combine_unit _ _ ((isCoprime_div_gcd_div_gcd (p := x) ne).map f)
  refine ⟨t,?_⟩
  rw [← one,← two,mul_left_comm t,← mul_add]
  exact ⟨mul_dvd_mul_left _ unit.dvd,mul_dvd_mul_left _ unit.dvd⟩

end

end MatrixMortality.Echo
