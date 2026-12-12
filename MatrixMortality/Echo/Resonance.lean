import MatrixMortality.Echo.Overtone

/-!
# Closing the output period

The regular pulses cancel against the periodic background. Its two
exceptions are the initial sign, and a possible pair of marked cells.
-/

namespace MatrixMortality.Echo.Beacon

/-- Bit carried by the sign of the output clock. -/
def phase (j : ℕ) : ℚ := (j%2 : ℕ)

theorem next_phase (j : ℕ) : phase (j+1) = 1-phase j := by
  unfold phase
  have low : (j+1)%2 + j%2 = 1 := by omega
  exact (eq_sub_iff_add_eq).mpr (by exact_mod_cast low)

variable (p : Beacon) (r : ℚ) (j : ℕ)

private theorem front_pulse : (-1:ℚ)^j*pulse r (p.front j) = -phase j ∧
    (-1:ℚ)^j*gain r (p.front j)*(-r)^(p.h+1-(p.front j).sum)= -r^(p.h+1) := by
  have even := p.h_even
  have big := p.h_big
  have data := p.head_data j
  have coeff : (-1:ℚ)^j * (-1:ℚ)^(p.front j).length = 1 := by
    rw [← pow_add,neg_pow_of_even 1 (by omega : (j+(p.front j).length)%2=0),one_pow]
  constructor
  · by_cases odd : j%2=1
    · have h : j%p.period≠0 := fun bad => by
        have : j%2=0 := Nat.mod_eq_zero_of_dvd (dvd_trans
          (Nat.dvd_of_mod_eq_zero p.even) (Nat.dvd_of_mod_eq_zero bad))
        omega
      rw [neg_pow_of_odd 1 odd]
      simp [front,h,odd,phase,pulse]
    · have zero : j%2=0 := by omega
      unfold front
      split <;> simp [zero,pulse,phase]
  · rw [gain,← mul_assoc,coeff,one_mul,← pow_add,Nat.add_sub_of_le (by omega)]
    exact neg_pow_of_odd _ (by omega)

private theorem left_score (unit : 1-r^p.b≠0) :
    (-1:ℚ)^j*(pulse r (p.left j)+gain r (p.left j)*rest r p.b) =
        -phase j - r^(p.h+1)/(1-r^p.b) ∧
    (-1:ℚ)^j*gain r (p.left j)=r^(p.h+1)*(r^p.b)^p.before j := by
  have ⟨openPulse,openGain⟩ := p.front_pulse r j
  have ⟨pausePulse,pauseGain⟩ := pulse_even r (p.counts j).2.1
  have ⟨score,step⟩ := steady r p.b (p.before j) p.b_odd unit
  let a := p.front j ++ [p.h+1-(p.front j).sum]
  have fst : (-1:ℚ)^j*pulse r a = -phase j-r^(p.h+1) := by
    simp only [a,pulse_append,pulse,sub_zero,mul_one]
    rw [mul_add,← mul_assoc,openPulse,openGain]
    ring
  have snd : (-1:ℚ)^j*gain r a = r^(p.h+1) := by
    simp only [a,gain_append,gain_cons,show gain r []=1 by simp [gain],mul_one]
    linear_combination -openGain
  have adjust : r^(p.h+1)*(1-rest r p.b) = r^(p.h+1)/(1-r^p.b) := by
    unfold rest
    field_simp
    ring
  rw [show p.left j=a++List.replicate (p.before j) p.b++List.replicate (p.pause j) 0
    from rfl]
  simp only [pulse_append,gain_append,pausePulse,pauseGain,mul_zero,add_zero,mul_one]
  constructor
  · linear_combination fst + snd * (pulse r (List.replicate (p.before j) p.b) +
      gain r (List.replicate (p.before j) p.b)*rest r p.b) + r^(p.h+1)*score - adjust
  · rw [← mul_assoc,snd,step]

private def core (j : ℕ) (x : Bool) :=
  p.left j ++ p.focus j x ++ List.replicate (p.after j) p.b

private theorem surge (x : Bool) :
    p.b*(r^(p.h+1)*(r^p.b)^p.before j)*
      ((p.early j:ℚ)*x.toNat*r^(p.b-1)*(1+r)*(1+r^p.b)) =
      p.marks r (p.output j x) := by
  have bpos := p.wide
  have hit : r^(p.b-1)*r=r^p.b := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [marks_output,← (p.counts j).2.2.2.2.1,weight,pow_succ,pow_succ]
  linear_combination p.b*(r^p.b)^p.before j*p.early j*x.toNat*r^p.h*(1+r)*(1+r^p.b)*hit

private theorem core_score (x : Bool) (unit : 1-r^p.b≠0) :
    (p.b:ℚ)*(-1:ℚ)^j*(pulse r (p.core j x)+gain r (p.core j x)*rest r p.b) =
      -(p.b:ℚ)*phase j - p.bias r + p.marks r (p.output j x) := by
  obtain ⟨start,shift⟩ := p.left_score r j unit
  have step := p.focus_score r j x unit
  have endStep := (steady r p.b (p.after j) p.b_odd unit).1
  simp only [core,pulse_append,gain_append,bias]
  linear_combination p.b*start + p.b*(-1:ℚ)^j*gain r (p.left j) * step +
    p.b*(-1:ℚ)^j*gain r (p.left j)*gain r (p.focus j x) * endStep +
    p.b*shift*((p.early j:ℚ)*x.toNat*r^(p.b-1)*(1+r)*(1+r^p.b)) + p.surge r j x

private def exitWait (j : ℕ) := (p.b-p.h-1)::List.replicate (p.pad j) 0

private theorem complete_clock (x : Bool) : p.clock j x=p.core j x ++ p.exitWait j := by
  simp [clock,core,right,exitWait,List.append_assoc]

private theorem exit_pulse :
    pulse r (p.exitWait j) = r^(p.b-p.h-1)*phase (j+1) := by
  have odd := p.b_odd
  have even := p.h_even
  have ample := p.enough
  have sign := (p.counts j).2.2.2.1
  rw [exitWait,pulse,neg_pow_of_even _ (by omega),next_phase]
  by_cases line : j%2=0
  · rw [(pulse_even r (by omega : p.pad j%2=0)).1]
    simp [phase,line]
  · rw [pulse_odd r (by omega : p.pad j%2=1)]
    have high : j%2=1 := by omega
    simp [phase,high]

private theorem core_gain (x : Bool) :
    (-1:ℚ)^j * gain r (p.core j x) = r^(p.core j x).sum := by
  have size := p.clock_length j x
  have sum := p.clock_sum j x
  have trim : (p.exitWait j).sum=p.b-p.h-1 := by simp [exitWait,List.sum_replicate]
  have odd := p.b_odd
  have even := p.h_even
  have ample := p.enough
  have sign := (p.counts j).2.2.2.1
  have total : p.b*(p.output j x).length%2=0 := by
    rw [Nat.mul_mod,output_even]; simp
  rw [complete_clock,List.length_append,exitWait,List.length_cons,List.length_replicate] at size
  rw [complete_clock,List.sum_append,trim] at sum
  rw [gain,←mul_assoc,←pow_add,neg_pow_of_even 1 (by omega),
    one_pow,one_mul,neg_pow_of_even _ (by omega)]

/-- Net signed contribution of a complete cell, including the next phase. -/
theorem clock_pulse (x : Bool) (unit : 1-r^p.b≠0) :
    (p.b:ℚ)*(-1:ℚ)^j*pulse r (p.clock j x) =
      -(p.bias r + p.b*phase j) + p.marks r (p.output j x) +
      (p.bias r + p.b*phase (j+1))*r^(p.b*(p.output j x).length) := by
  have sum := p.clock_sum j x
  have trim : (p.exitWait j).sum=p.b-p.h-1 := by simp [exitWait,List.sum_replicate]
  rw [complete_clock,List.sum_append,trim] at sum
  have extra : r^(p.core j x).sum*r^p.b=r^(p.h+1)*r^(p.b*(p.output j x).length) := by
    rw [← pow_add,← pow_add,show (p.core j x).sum+p.b=p.h+1+p.b*(p.output j x).length
      by have := p.enough; omega]
  have flip : (p.b:ℚ)*r^(p.core j x).sum*rest r p.b =
      -(p.bias r*r^(p.b*(p.output j x).length)) := by
    unfold bias rest
    field_simp
    linear_combination -(p.b:ℚ)*extra
  have endTime := congrArg (r^·) sum
  rw [pow_add] at endTime
  rw [complete_clock,pulse_append,exit_pulse]
  linear_combination p.core_score r j x unit +
    p.b*p.core_gain r j x*(r^(p.b-p.h-1)*phase (j+1)-rest r p.b) +
    p.b*phase (j+1)*endTime - flip

end MatrixMortality.Echo.Beacon
