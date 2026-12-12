import MatrixMortality.Pendulum.Portal
import MatrixMortality.Pendulum.Aim

/-!
# A passage with three cancelling pairs

At n commits the total wait is n−1. The ratio is −r. Shifting waits
between the second and third pairs changes the input coefficient
without changing the output at all.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock

/-- Last adjustable passage. The entry zero stands for −1. -/
def rudder (n l : ℕ) := [0,0,n-l,0,l,0] ++ List.replicate (n-6) 0

variable (p : Beacon)

theorem choose_time (bound : ℕ) :
    ∃ c : ℕ, p.period∣c ∧ 6+bound≤p.b*c ∧ 1+p.rate∣((p.b*c:ℕ):p.coins) := by
  obtain ⟨S,ringS,fin,f,_,same⟩ := p.test p.plus_one_ne
  obtain ⟨k,pos,vanish⟩ := p.finite_index p.plus_one_ne f (by
    simpa only [map_zero] using (same (1+p.rate) 0).mpr (by simp))
  have mult : 1+p.rate∣(k:p.coins) := by
    simpa using (same k 0).mp (by rw [map_natCast,map_zero,vanish])
  refine ⟨p.period*(6+bound)*k,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_,?_⟩
  · have one := le_mul_of_one_le_left (Nat.zero_le (6+bound)) p.pos
    exact one.trans ((le_mul_of_one_le_right (Nat.zero_le _) pos).trans
      (le_mul_of_one_le_left (Nat.zero_le _) p.b_pos))
  · rw [← mul_assoc p.b,Nat.cast_mul]
    exact dvd_mul_of_dvd_right mult _

theorem rudder_entry (n l : ℕ) : Entry (rudder n l) := ⟨_,rfl⟩

private theorem rudder_data {n l : ℕ} (low : 6≤n) (ok : l≤n) :
    (rudder n l).length=n ∧ (rudder n l).sum=n ∧
    value p.r (rudder n l)=p.r^2*n + (p.r^4-p.r^2)*l := by
  unfold rudder
  refine ⟨?_,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  · simp [List.sum_replicate]
    omega
  · rw [value_append,value_zeros]
    simp only [value,Nat.cast_sub ok,Nat.cast_zero]
    ring

theorem rudder_timing {n l : ℕ} (low : 6≤n) (ok : l≤n) (even : n%2=0) :
    p.ratio (rudder n l)= -p.r ∧
    p.toll (rudder n l) = -(p.r^(n-1)+1)*p.bias p.r := by
  obtain ⟨size,sum,_⟩ := p.rudder_data low ok
  have pulses : pulse p.r (rudder n l)=0 := by
    rw [rudder,pulse_append,(pulse_even p.r (by omega : (n-6)%2=0)).1]
    simp [pulse]
  have high : p.r^n=p.r^(n-1)*p.r := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have speed : p.speed (rudder n l)= -p.r^(n-1) := by
    rw [Beacon.speed,gain,sum,size,neg_pow_of_even 1 even,
      neg_pow_of_even p.r even,one_pow,high,div_eq_iff (neg_ne_zero.mpr p.nonzero)]
    ring
  rw [ratio,toll,speed,call,pulses,size,high]
  constructor
  · rw [div_eq_iff (neg_ne_zero.mpr (pow_ne_zero _ p.nonzero))]
    ring
  · ring

/-- Input cost at zero shift. -/
def tilt (c : ℕ) : p.coins := -1+p.rate^2*(p.b*c:ℕ)-p.bill c

theorem rudder_cost {c l : ℕ} (low : 6≤p.b*c) (sync : p.period∣c) (ok : l≤p.b*c) :
    p.charge (rudder (p.b*c) l)=
      ((p.tilt c+l*p.rate^2*(1+p.rate)*(p.rate-1):p.coins):ℚ) := by
  obtain ⟨size,_,val⟩ := p.rudder_data low ok
  rw [charge,bid,size,val]
  simp [tilt,p.bill_val sync]
  ring

theorem tilt_odd {c : ℕ} (whole : 1+p.rate∣((p.b*c:ℕ):p.coins)) :
    1+p.rate∣p.tilt c+1 := by
  rw [tilt,show -1+p.rate^2*((p.b*c:ℕ):p.coins)-p.bill c+1=
    p.rate^2*((p.b*c:ℕ):p.coins)-p.bill c by ring]
  exact dvd_sub (dvd_mul_of_dvd_right whole _) (p.bill_even _)

namespace Seed
variable {p} (v : Seed p)

/-- Numerator of the delayed output cost, at a common clock length. -/
def echo (n : ℕ) : p.coins :=
  p.rate^(p.lag v.bits)*p.b*p.rate^(p.h+1)*(p.rate^(n-1)+1)

theorem echo_even {n : ℕ} (low : 6≤n) (even : n%2=0) :
    1+p.rate∣v.echo n := by
  refine dvd_mul_of_dvd_right ?_ _
  have h := sub_dvd_pow_sub_pow p.rate (-1) (n-1)
  rw [(Nat.odd_iff.mpr (by omega : (n-1)%2=1)).neg_one_pow,
    sub_neg_eq_add,add_comm p.rate,sub_neg_eq_add] at h
  exact h

theorem echo_value {n l : ℕ} (low : 6≤n) (ok : l≤n) (even : n%2=0) :
    (p.orbit:ℚ)*(v.Y*p.toll (rudder n l))=(v.echo n:ℚ) := by
  rw [(p.rudder_timing low ok even).2]
  have nz := p.scale.ne_one p.b_pos
  simp [orbit,echo,Y,boost,bias]
  change 1-p.r^p.b≠0 at nz
  field_simp
  ring

end Seed
end MatrixMortality.Echo.Beacon
