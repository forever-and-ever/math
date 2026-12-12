import MatrixMortality.Pendulum.Selector

/-!
# Choosing the terminal line

A blank period increases the excess by a fixed stride. The stride is a
unit in the translation ring, so we can simultaneously select the
terminal phase at r = −1 and gain arbitrarily many factors of rᵇ−1.
-/

namespace MatrixMortality.Echo

section
variable {S : Type} [CommRing S]

theorem cycle_mod (x : S) (n : ℕ) : x-1∣x^n-1 := by
  simpa using sub_dvd_pow_sub_pow x 1 n

theorem partial_sum (x : S) (n : ℕ) :
    x-1 ∣ (∑ i ∈ Finset.range n, x^i)-(n:S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,add_sub_add_comm]
    exact dvd_add ih (cycle_mod x n)

theorem gain_power {x : S} {a : ℕ} (jump : x-1∣(a:S)) (n k : ℕ) :
    (x-1)^(k+1) ∣ x^(n*a^k)-1 := by
  induction k with
  | zero => simpa using cycle_mod x n
  | succ k ih =>
    let y := x^(n*a^k)
    have extra : x-1∣∑ i ∈ Finset.range a, y^i := by
      have one : x-1∣y-1 := cycle_mod _ _
      have two := dvd_trans one (partial_sum y a)
      exact (dvd_sub_left jump).mp two
    rw [pow_succ _ (k+1),pow_succ a,mul_comm ((x-1)^(k+1)),← mul_assoc n,
      pow_mul x (n*a^k),← geom_sum_mul]
    exact mul_dvd_mul extra ih

theorem coprime_lift {x y z : S} (h : IsCoprime x y) (diff : y∣z-x) :
    IsCoprime z y := by
  obtain ⟨k,eq⟩ := diff
  rw [show z=x+y*k by linear_combination eq]
  exact h.add_mul_left_left k

theorem unit_coprime {x : S} (u : IsUnit x) (y : S) : IsCoprime x y := by
  obtain ⟨a,h⟩ := isUnit_iff_exists_inv'.mp u
  exact ⟨a,0,by rw [zero_mul,add_zero,h]⟩

end

namespace Beacon
variable (p : Beacon)

/-- Denominator of the periodic output train, up to sign. -/
def orbit := p.rate^p.b-1

theorem orbit_ne : p.orbit≠0 := by
  intro eq
  have e := congrArg p.coins.subtype eq
  simp [orbit] at e
  exact (one_lt_pow₀ p.above p.b_pos.ne').ne' (sub_eq_zero.mp e)

theorem contrast : IsCoprime p.orbit (1+p.rate) := by
  refine coprime_lift (unit_coprime p.two_unit.neg _) ?_
  have odd : (-1:p.coins)^p.b= -1 :=
    (Nat.odd_iff.mpr p.b_odd).neg_one_pow
  have diff := sub_dvd_pow_sub_pow p.rate (-1) p.b
  rw [odd,sub_neg_eq_add,add_comm,sub_neg_eq_add] at diff
  rw [orbit,show p.rate^p.b-1- -2=p.rate^p.b+1 by ring]
  exact diff

/-- Every residue class contains an ordinary natural number. -/
theorem choose_nat {c : p.coins} (nz : c≠0) (a : p.coins) :
    ∃ k : ℕ, c∣k-a := by
  obtain ⟨S,ringS,fin,f,onto,eq⟩ := p.test nz
  obtain ⟨k,h⟩ := onto (f a)
  exact ⟨k,(eq _ _).mp (by rw [map_natCast]; exact h)⟩

private theorem factor :
    ∃ k : ℕ, p.orbit ∣ ((1+p.stride*k:ℕ):p.coins) ∧
      1+p.rate ∣ ((1+p.stride*k:ℕ):p.coins)-1 := by
  obtain ⟨u,v,one⟩ := p.contrast
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp p.stride_unit
  obtain ⟨k,h,hk⟩ := p.choose_nat (mul_ne_zero p.orbit_ne p.plus_one_ne)
    (-(1+p.rate)*v*s)
  refine ⟨k,?_,?_⟩
  · refine ⟨u+p.stride*(1+p.rate)*h,?_⟩
    push_cast
    linear_combination (p.stride:p.coins)*hk-one-(1+p.rate)*v*hs
  · refine ⟨(p.stride:p.coins)*(p.orbit*h-v*s),?_⟩
    push_cast
    linear_combination (p.stride:p.coins)*hk

private theorem start_phase (j : ℕ) :
    ∃ k : ℕ, 1+p.rate ∣ ((j+p.stride*k:ℕ):p.coins)-1 := by
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp p.stride_unit
  obtain ⟨k,h,hk⟩ := p.choose_nat p.plus_one_ne (s*(1-j))
  refine ⟨k,p.stride*h,?_⟩
  push_cast
  linear_combination (p.stride:p.coins)*hk+(1-(j:p.coins))*hs

private theorem arrange (j n : ℕ) :
    ∃ i k : ℕ, 2*p.b*i = 2*p.b*j+p.stride*k ∧
      1+p.rate∣(i:p.coins)-1 ∧ p.orbit^(n+1)∣p.rate^(2*p.b*i)-1 := by
  obtain ⟨a,step,phase⟩ := p.factor
  obtain ⟨d,init⟩ := p.start_phase j
  let m := j+p.stride*d
  let t := 1+p.stride*a
  have mul : ∃ k, t^n=1+p.stride*k := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨k,h⟩ := ih
      exact ⟨a+k*t,by rw [pow_succ,h]; unfold t; ring⟩
  obtain ⟨k,h⟩ := mul
  refine ⟨m*t^n,2*p.b*(d+m*k),?_,?_,?_⟩
  · rw [h]; unfold m; ring
  · have rep := dvd_trans phase (cycle_mod (t:p.coins) n)
    push_cast
    rw [show (m:p.coins)*t^n-1=(m-1)+(m:p.coins)*(t^n-1) by ring]
    exact dvd_add init (dvd_mul_of_dvd_right rep _)
  · rw [show 2*p.b*(m*t^n)=p.b*(2*m*t^n) by ring,pow_mul]
    exact gain_power step (2*m) n

/-- A possible terminal exponent with a controllable quotient by 1+r. -/
theorem phase_choice (j n : ℕ) :
    ∃ (k : ℕ) (h : p.coins),
      p.rate^(2*p.b*j+p.stride*k)=1+(1+p.rate)*h ∧
      IsCoprime h (1+p.rate) ∧ p.orbit^(n+1)∣h := by
  obtain ⟨i,k,eq,init,high⟩ := p.arrange j n
  let m := 2*p.b*i
  let h := -(∑ u ∈ Finset.range m, (-p.rate)^u)
  have term : p.rate^m-1=(1+p.rate)*h := by
    have sign : (-p.rate)^m=p.rate^m := by
      rw [neg_pow,show (-1:p.coins)^m=1 from
        (even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).neg_one_pow,one_mul]
    unfold h
    rw [← sign]
    linear_combination -(geom_sum_mul (-p.rate) m)
  have cop : IsCoprime h (1+p.rate) := by
    have iUnit := coprime_lift (unit_coprime (isUnit_one : IsUnit (1:p.coins)) _) init
    have mUnit : IsCoprime (m:p.coins) (1+p.rate) := by
      unfold m
      push_cast
      exact (unit_coprime (p.two_unit.mul p.b_unit) _).mul_left iUnit
    refine coprime_lift mUnit.neg_left ?_
    obtain ⟨w,hw⟩ := partial_sum (-p.rate) m
    exact ⟨w,by unfold h; linear_combination -hw⟩
  refine ⟨k,h,?_,cop,p.contrast.pow_left.dvd_of_dvd_mul_left ?_⟩
  · rw [← eq,add_comm,← term,sub_add_cancel]
  · rw [← term]
    exact high

end Beacon
end MatrixMortality.Echo
