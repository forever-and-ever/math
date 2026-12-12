import MatrixMortality.Pendulum.Flex

/-! # Adjustments by quiet suffixes -/

namespace MatrixMortality.Echo.Beacon
open RationalBlock
variable (p : Beacon)

/-- One neutral passage beginning with the extrapolated wait. -/
def idle := p.debt p.bar

theorem idle_entry : Entry p.idle := ⟨_,rfl⟩
theorem idle_length : p.idle.length=p.span :=
  p.bar_opens.debt_length.trans p.bar_length

theorem idle_speed : p.speed p.idle=p.r^p.span :=
  p.bar_opens.debt_pulse.2.trans p.bar_gain

theorem idle_toll : p.toll p.idle=0 := by
  rw [toll,idle,p.bar_opens.debt_pulse.1,p.bar_opens.debt_pulse.2,
    neg_mul,p.bar_pulse,p.bar_gain,neg_add_cancel]

theorem idle_cost : ∃ k : p.coins, p.charge p.idle=(((1+p.rate)*k:p.coins):ℚ) := by
  obtain ⟨a,price,_⟩ := p.bar_cost
  refine ⟨a+3*(p.rate-1),?_⟩
  rw [charge,p.idle_length,idle,p.bar_opens.debt_value]
  simp
  simp at price
  linear_combination price

/-- A cost adjustment of arbitrary prescribed residue, with clock ratio one. -/
theorem adjust {w : List ℕ} (entry : Entry w) (level : p.speed w=p.r^w.length)
    {k : p.coins} (fee : p.charge w=(((1+p.rate)*k:p.coins):ℚ))
    (c z : p.coins) (nz : c≠0) :
    ∃ (t : List ℕ) (a : p.coins), Entry t ∧ p.ratio t=1 ∧
      p.toll t=p.toll w ∧ p.charge t=(((1+p.rate)*a:p.coins):ℚ) ∧ c∣a-z := by
  obtain ⟨x,hx⟩ := (p.rate_unit.pow w.length).dvd (a := z-k)
  obtain ⟨tail,a,quiet,paid,diff⟩ := p.flex c x nz
  refine ⟨w++tail,k+p.rate^w.length*a,entry.append _,?_,?_,?_,?_⟩
  · rw [ratio,speed_append,quiet.1,level,List.length_append,pow_add]
    exact div_self (mul_ne_zero (pow_ne_zero _ p.nonzero) (pow_ne_zero _ p.nonzero))
  · rw [toll_append,quiet.1,neg_mul,quiet.2,neg_add_cancel,mul_zero,add_zero]
  · rw [charge_append,fee,← price,paid]
    simp
    ring
  · obtain ⟨b,hb⟩ := diff
    exact ⟨p.rate^w.length*b,by linear_combination p.rate^w.length*hb-hx⟩

namespace Seed

variable {p} (v : Seed p)

/-- All congruence classes of the denominator in the affine family. -/
theorem dial {u : p.coins} (cost : v.m=(((1+p.rate)*u:p.coins):ℚ))
    (c z : p.coins) (nz : c≠0) :
    ∃ (w : List ℕ) (l : p.coins), Entry w ∧ p.ratio w=1 ∧ p.toll w=0 ∧
      v.m-p.charge w=(((1+p.rate)*l:p.coins):ℚ) ∧ c∣l-z := by
  obtain ⟨a,paid⟩ := p.idle_cost
  obtain ⟨w,b,e,h,t,g,d⟩ := p.adjust p.idle_entry
    (by rw [idle_length,idle_speed]) paid c (u-z) nz
  refine ⟨w,u-b,e,h,t.trans p.idle_toll,?_,?_⟩
  · rw [cost,g,mul_sub]
    rfl
  · rw [show u-b-z= -(b-(u-z)) by ring]
    exact dvd_neg.mpr d

end Seed
end MatrixMortality.Echo.Beacon
