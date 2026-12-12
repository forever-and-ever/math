import MatrixMortality.Pendulum.Ink

/-!
# Constant-speed blocks

A single blank cell emits two whole periods. Add cancelling commits
until both clocks advance by exactly that amount. Moving the initial
pair has no effect on the output. Advancing the first ordinary pulse,
on the other hand, produces one unit of output in the chart of lines.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock

variable (p : Beacon)

/-- Common clock increment of the neutral block. -/
def span := 2*p.periodSize
/-- A neutral block with the usual synchronizer. -/
def bar := p.clock 0 false ++ List.replicate (p.span-p.b) 0
/-- Advance only the first ordinary pulse by one tick. -/
def nick := 2::0::(p.h-2)::(p.b+1)::p.bar.drop 4
/-- Common clock multiplier of a neutral block. -/
def R := p.rate^p.span

theorem R_unit : IsUnit p.R := p.rate_unit.pow _
@[simp] theorem R_val : (p.R:ℚ)=p.r^p.span := by simp [R]

theorem span_even : p.span%2=0 := by simp [span,Nat.mul_mod_right]

theorem bar_length : p.bar.length=p.span := by
  have high : p.b≤p.periodSize := le_mul_of_one_le_left (by omega) p.pos
  rw [bar,List.length_append,clock_length,List.length_replicate,Nat.add_sub_of_le
    (by unfold span; omega)]

theorem bar_sum : p.bar.sum=p.span := by
  rw [bar,List.sum_append,List.sum_replicate,smul_eq_mul,mul_zero,add_zero,
    clock_sum,output_size]
  simp only [span,periodSize,Bool.toNat_false,mul_zero,add_zero]
  ring

theorem bar_even : value (-1) p.bar=0 := by
  rw [bar,value_append,value_zeros,clock_alternates]; ring

theorem bar_form : ∃ w, p.bar=2::0::(p.h-1)::p.b::w := by
  have := p.even
  have := p.pos
  have active : 0<p.before 0 := by unfold before; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero active.ne'
  simp [bar,clock,left,ht,List.replicate_succ,front,show p.h+1-2=p.h-1 by omega]

theorem bar_opens : p.Opens p.bar := by
  obtain ⟨w,h⟩ := p.bar_form
  exact ⟨p.b::w,h⟩

theorem bar_gain : gain p.r p.bar=p.r^p.span := by
  rw [gain,p.bar_length,p.bar_sum,neg_pow_of_even 1 p.span_even,
    neg_pow_of_even p.r p.span_even,one_pow,one_mul]

theorem bar_pulse : (p.b:ℚ)*pulse p.r p.bar=(p.r^p.span-1)*p.bias p.r := by
  have high : p.b≤p.periodSize := le_mul_of_one_le_left (by omega) p.pos
  have padding : (p.span-p.b)%2=1 := by
    have := p.b_odd
    unfold span
    omega
  have time : p.b*(p.output 0 false).length=p.span := by
    rw [← clock_sum,← p.bar_sum]
    simp [bar,List.sum_replicate]
  have pulse := p.clock_pulse p.r 0 false (p.scale.ne_one p.b_pos)
  rw [time] at pulse
  have marks : p.marks p.r (p.output 0 false)=0 := by simp [output]
  simp [marks,phase] at pulse
  have turn : gain p.r (p.clock 0 false) = -p.r^p.span := by
    rw [gain,clock_length,clock_sum,time,neg_pow_of_odd 1 p.b_odd,
      neg_pow_of_even p.r p.span_even,one_pow,neg_one_mul]
  rw [bar,pulse_append,pulse_odd _ padding,turn]
  linear_combination pulse

theorem nick_form :
    p.nick.length=p.span ∧ gain p.r p.nick=p.r^p.span ∧
      pulse p.r p.nick=pulse p.r p.bar+p.r^p.h*(1+p.r) := by
  obtain ⟨w,eq⟩ := p.bar_form
  have := p.h_big
  have time := p.bar_sum
  have size := p.bar_length
  rw [eq] at time size
  have n : p.nick=2::0::(p.h-2)::(p.b+1)::w := by simp [nick,eq]
  have total : p.nick.sum=p.span := by
    simp only [n,List.sum_cons] at time ⊢
    omega
  have len : p.nick.length=p.span := by rw [n]; exact size
  refine ⟨len,?_,?_⟩
  · rw [gain,total,len,neg_pow_of_even 1 p.span_even,neg_pow_of_even p.r p.span_even,
      one_pow,one_mul]
  · have times : (-p.r)^2*(-p.r)^(p.h-2)=p.r^p.h := by
      rw [← pow_add,show 2+(p.h-2)=p.h by omega,neg_pow_of_even p.r p.h_even]
    have shift : p.h-1=p.h-2+1 := by omega
    rw [n,eq]
    simp only [pulse,pow_zero,shift,pow_succ]
    linear_combination (1+p.r)*times

/-- The cost of the neutral block, divided by r+1. -/
theorem bar_cost : ∃ a : p.coins,
    value p.r p.bar+(p.r^p.span-1)*p.readout p.scale 0=(((1+p.rate)*a:p.coins):ℚ) ∧
    IsCoprime a (p.rate-1) := by
  let n := p.period*2
  have size : p.span=p.b*n := by unfold span periodSize n; ring
  have sync : p.period∣n := dvd_mul_right _ _
  obtain ⟨a,eq⟩ := dvd_sub (p.ink_even p.bar_even) (p.bill_even n)
  refine ⟨a,?_,?_⟩
  · rw [← eq]
    simp [p.bill_val sync,size]
    ring
  · have mod := dvd_sub (p.ink_sum p.bar) (p.bill_sum n)
    rw [p.bar_sum] at mod
    have factor : p.rate-1∣(1+p.rate)*a-((p.span:p.coins)-
        p.b*(2*p.period*n:p.coins)) := by
      obtain ⟨k,h⟩ := mod
      refine ⟨k,?_⟩
      linear_combination h-eq
    obtain ⟨k,h⟩ := factor
    have unit : IsUnit ((p.span:p.coins)-p.b*(2*p.period*n:p.coins)) := by
      have head : (1:ℕ)≤2*p.period := by have := p.pos; omega
      have same : (p.span:p.coins)-p.b*(2*p.period*n:p.coins) =
          - ((2*p.period-1:ℕ):p.coins)*2*p.periodSize := by
        rw [span,Nat.cast_sub head,periodSize]
        unfold n
        push_cast
        ring
      rw [same]
      exact (p.span_unit.neg.mul p.two_unit).mul p.period_unit
    obtain ⟨j,one⟩ := isUnit_iff_exists_inv.mp unit
    refine ⟨(1+p.rate)*j,-k*j,?_⟩
    linear_combination j*h+one

end MatrixMortality.Echo.Beacon
