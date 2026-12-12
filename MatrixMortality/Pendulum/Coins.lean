import MatrixMortality.Pendulum.Entry

/-!
# The ring of translations

The denominators of a translation can contain the primes of the two
clock parameters. Each finite congruence in this ring can be addressed
by a natural number.
-/

namespace MatrixMortality.Echo

section
variable {S : Type} [CommRing S]

/-- In a finite ring the invertible elements have finite order. -/
theorem unit_cycle [Finite S] {x : S} (u : IsUnit x) : ∃ n : ℕ, 0<n ∧ x^n=1 := by
  obtain ⟨t,rfl⟩ := u
  exact ⟨orderOf t,orderOf_pos _,by rw [← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; rfl⟩

/-- The prime subring is finite once a positive integer vanishes. -/
theorem small_cast {n : ℕ} (pos : 0<n) (vanish : (n:S)=0) (z : ℤ) :
    ∃ i : Fin n, (i.val:S)=z := by
  have low := Int.emod_nonneg z (by omega : (n:ℤ)≠0)
  have high := Int.emod_lt_of_pos z (by omega : (0:ℤ)<n)
  refine ⟨⟨(z%n).toNat,by omega⟩,?_⟩
  have both := congrArg (fun v : ℤ => (v:S)) (Int.emod_add_mul_ediv z n)
  change ((z%n).toNat:S)=(z:S)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg low]
  simpa [vanish] using both

theorem inverse_cast {n : ℕ} (pos : 0<n) (vanish : (n:S)=0)
    (d : ℤ) (unit : IsUnit (d:S)) : ∃ j : ℕ, (d:S)*j=1 := by
  choose r eq using fun i : ℕ => small_cast pos vanish (d^i)
  obtain ⟨a,b,neq,same⟩ := Finite.exists_ne_map_eq_of_infinite r
  have repeatCast {i k : ℕ} (lt : i<k) (rep : r i=r k) :
      ∃ j : ℕ, (d:S)*j=1 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt lt
    have e : (d:S)^i=(d:S)^(i+t+1) := by
      rw [← Int.cast_pow,← eq i,rep,eq,Int.cast_pow]
    obtain ⟨j,hj⟩ := small_cast pos vanish (d^t)
    refine ⟨j.val,?_⟩
    refine (unit.pow i).mul_left_cancel ?_
    rw [hj,Int.cast_pow,← pow_succ',← pow_add,← add_assoc,mul_one]
    exact e.symm
  rcases lt_or_gt_of_ne neq with lt|gt
  · exact repeatCast lt same
  · exact repeatCast gt same.symm

end

namespace Beacon
variable (p : Beacon)

/-- Product of the numerator and denominator of the radix. -/
def mint : ℤ := p.scale.p*p.scale.q

theorem mint_pos : 0<p.mint :=
  mul_pos (by have := p.scale.pos; unfold Scale.p; omega) p.scale.pos

/-- The subring of the rationals obtained by inverting the two clock parameters. -/
def coins : Subring ℚ where
  carrier := {x | ∃ (n : ℕ) (a : ℤ), x*(p.mint:ℚ)^n=a}
  add_mem' := by
    rintro x y ⟨i,a,ha⟩ ⟨j,b,hb⟩
    refine ⟨i+j,a*p.mint^j+b*p.mint^i,?_⟩
    push_cast
    rw [pow_add]
    linear_combination (p.mint:ℚ)^j*ha+(p.mint:ℚ)^i*hb
  mul_mem' := by
    rintro x y ⟨i,a,ha⟩ ⟨j,b,hb⟩
    refine ⟨i+j,a*b,?_⟩
    rw [Int.cast_mul,← ha,← hb,pow_add]
    ring
  neg_mem' := by
    rintro x ⟨i,a,h⟩
    exact ⟨i,-a,by rw [Int.cast_neg,neg_mul,h]⟩
  one_mem' := ⟨0,1,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩

theorem principal : IsUnit (p.mint:p.coins) := by
  have nz : (p.mint:ℚ)≠0 := by exact_mod_cast p.mint_pos.ne'
  let j : p.coins := ⟨(p.mint:ℚ)⁻¹,1,1,by simp [nz]⟩
  exact IsUnit.of_mul_eq_one j (by ext; simp [j,nz])

theorem q_unit : IsUnit (p.scale.q:p.coins) := by
  have h := p.principal
  rw [mint,Int.cast_mul] at h
  exact (IsUnit.mul_iff.mp h).2

theorem p_unit : IsUnit (p.scale.p:p.coins) := by
  have h := p.principal
  rw [mint,Int.cast_mul] at h
  exact (IsUnit.mul_iff.mp h).1

theorem stride_unit : IsUnit (p.stride:p.coins) := by
  have h := p.q_unit
  change IsUnit (((8*(p.b:ℤ)+1)*p.stride:ℤ):p.coins) at h
  rw [Int.cast_mul,Int.cast_natCast] at h
  exact (IsUnit.mul_iff.mp h).2

theorem period_unit : IsUnit (p.periodSize:p.coins) := by
  have h := p.stride_unit
  rw [stride,Nat.cast_mul] at h
  exact (IsUnit.mul_iff.mp h).2

theorem span_unit : IsUnit ((2*p.period-1:ℕ):p.coins) := by
  have h := p.stride_unit
  rw [stride,Nat.cast_mul] at h
  exact (IsUnit.mul_iff.mp h).1

theorem b_unit : IsUnit (p.b:p.coins) := by
  have h := p.period_unit
  rw [periodSize,Nat.cast_mul] at h
  exact (IsUnit.mul_iff.mp h).2

theorem two_unit : IsUnit (2:p.coins) := by
  obtain ⟨k,eq⟩ := Nat.dvd_of_mod_eq_zero p.even
  have h := p.period_unit
  rw [periodSize,eq,mul_assoc,Nat.cast_mul,Nat.cast_ofNat] at h
  exact (IsUnit.mul_iff.mp h).1

/-- Radix as a unit of the ring of translations. -/
def rate : p.coins :=
  ⟨p.r,1,p.scale.p^2,by
    rw [mint,pow_one,Int.cast_mul,Int.cast_pow]
    linear_combination (p.scale.p:ℚ)*p.scale.balance⟩

@[simp] theorem rate_val : (p.rate:ℚ)=p.r := rfl

theorem rate_balance : (p.scale.q:p.coins)*p.rate=p.scale.p := by
  ext
  simpa using p.scale.balance

theorem rate_unit : IsUnit p.rate :=
  (IsUnit.mul_iff.mp (p.rate_balance.symm ▸ p.p_unit : IsUnit ((p.scale.q:p.coins)*p.rate))).2

theorem plus_one_ne : 1+p.rate≠0 := by
  intro h
  have e := congrArg p.coins.subtype h
  simp at e
  linarith [p.positive]

theorem finite_index {z : p.coins} (nz : z≠0) {S : Type} [CommRing S]
    (f : p.coins →+* S) (hit : f z=0) : ∃ n : ℕ, 0<n ∧ (n:S)=0 := by
  obtain ⟨n,a,ha⟩ := z.property
  have same : z*(p.mint:p.coins)^n=a := by ext; simpa using ha
  have high : a≠0 := by
    intro zero
    have := mul_ne_zero nz (p.principal.pow n).ne_zero
    exact this (by rw [same,zero,Int.cast_zero])
  have low : (a:S)=0 := by rw [← map_intCast f,← same,map_mul,hit,zero_mul]
  exact ⟨a.natAbs,by omega,by
    rcases le_total 0 a with pos|neg
    · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg pos,low]
    · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos neg,Int.cast_neg,low,neg_zero]⟩

theorem small {S : Type} [CommRing S] (f : p.coins →+* S)
    (onto : Function.Surjective f) {n : ℕ} (pos : 0<n) (zero : (n:S)=0) :
    Function.Surjective (fun i : Fin n => (i.val:S)) := by
  rintro x
  obtain ⟨b,rfl⟩ := onto x
  obtain ⟨k,a,ha⟩ := b.property
  have same : b*(p.mint:p.coins)^k=a := by ext; simpa using ha
  have unit : IsUnit (p.mint:S) := by simpa using p.principal.map f
  obtain ⟨j,hj⟩ := inverse_cast pos zero p.mint unit
  obtain ⟨i,hi⟩ := small_cast pos zero (a*j^k)
  refine ⟨i,?_⟩
  change (i.val:S)=f b
  rw [hi,Int.cast_mul,Int.cast_pow,Int.cast_natCast,← map_intCast f,← same,map_mul,
    map_pow,map_intCast,mul_assoc,← mul_pow,hj,one_pow,mul_one]

/-- Every nonzero congruence of the translation ring is a finite cyclic ring. -/
theorem test {c : p.coins} (nz : c≠0) :
    ∃ (S : Type) (_ : CommRing S) (_ : Finite S) (f : p.coins →+* S),
      Function.Surjective (fun n : ℕ => (n:S)) ∧ ∀ a b, f a=f b ↔ c∣a-b := by
  let I := Ideal.span {c}
  let f := Ideal.Quotient.mk I
  have hit : f c=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨n,pos,zero⟩ := p.finite_index nz f hit
  have onto := p.small f Ideal.Quotient.mk_surjective pos zero
  refine ⟨_,inferInstance,Finite.of_surjective _ onto,f,?_,fun a b => ?_⟩
  · intro x
    obtain ⟨i,hi⟩ := onto x
    exact ⟨i.val,hi⟩
  · exact Ideal.Quotient.eq.trans Ideal.mem_span_singleton

end Beacon
end MatrixMortality.Echo
