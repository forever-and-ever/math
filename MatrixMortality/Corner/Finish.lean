import MatrixMortality.Corner.Overlap
import MatrixMortality.Corner.Lead

/-! # Completing a blank test with the marked block at row zero -/

namespace MatrixMortality.Echo.Beacon
open RationalBlock

variable (p : Beacon)

theorem sight_eq :
    value p.scale.r (p.clock 0 true)+p.scale.r^p.b*p.sight=p.readout p.scale 0 := by
  have pos : 0<p.scale.r := lt_trans zero_lt_one p.scale.big
  rw [value_clock,one_mark,drum_rotate,sight,zero_add]
  field_simp
  ring

theorem horizon_eq (fire : p.fire 0=some 1) :
    (p.b:ℚ)*pulse p.scale.r (p.clock 0 true)+
      gain p.scale.r (p.clock 0 true)*p.horizon= -p.bias p.scale.r := by
  have pos : 0<p.scale.r := lt_trans zero_lt_one p.scale.big
  have score := p.clock_pulse p.scale.r 0 true (p.scale.ne_one p.b_pos)
  have tag : p.early 0=1 := by simp [early,fire]
  have slot : p.place 0=1 := by simp [place,fire]
  have steps : p.b*(p.output 0 true).length=2*(p.periodSize+p.b) := by
    rw [output_size,Bool.toNat_true,periodSize]
    ring
  rw [marks_output,tag,slot,Bool.toNat_true,steps] at score
  rw [clock_gain,steps,horizon]
  have scale : p.scale.r^(2*(p.periodSize+p.b)) /
      p.scale.r^(p.periodSize+p.b)=(p.scale.r^p.b)^(p.period+1) := by
    rw [two_mul,pow_add,mul_div_cancel_right₀ _ (pow_pos pos _).ne',
      periodSize,mul_comm p.period,← Nat.mul_succ,pow_mul]
  simp only [phase,Nat.zero_mod,zero_add,Nat.mod_eq_of_lt (by decide : 1<2),
    Nat.cast_zero,Nat.cast_one,pow_zero] at score
  linear_combination score-p.weight p.scale.r*(1+p.scale.r^p.b)*scale

theorem close (fire : p.fire 0=some 1) (j : ℕ) (q : List Bool) (ks : List ℕ) :
    p.Return j q (ks++p.clock 0 true) 0 ↔ p.Match p.scale j q ks 0 := by
  have cost (ws : List ℕ) : value p.scale.r (ws++[0])=value p.scale.r ws := by
    simp [value_append,value]
  rw [Return,Match,cost,cost,value_append,List.length_append,clock_length,pow_add]
  simp only [noise,gain_append,pulse_append,pow_zero]
  constructor
  · intro h
    linear_combination h-p.scale.r^ks.length*p.sight_eq +
      p.scale.r^(p.b*q.length)*(-1:ℚ)^j*gain p.scale.r ks*p.horizon_eq fire
  · intro h
    linear_combination h+p.scale.r^ks.length*p.sight_eq -
      p.scale.r^(p.b*q.length)*(-1:ℚ)^j*gain p.scale.r ks*p.horizon_eq fire

theorem reject_double (fire : p.fire 0=some 1) (j : ℕ) (sync : j%p.period=0)
    (m : ℕ) : ¬p.Return j (true::List.replicate m false) (p.overlay true) 0 := by
  intro hit
  obtain ⟨turn,bad⟩ := p.double_overlay fire
  have even : j%2=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero p.even)
      (Nat.dvd_of_mod_eq_zero sync))
  rw [Return,overlay_length,drum_reset _ _ sync,
    show true::List.replicate m false=[true]++List.replicate m false from rfl,marks_append,
    marks_blank,mul_zero,add_zero,value_append,overlay_length,overlay_value,
    show value p.scale.r [0]=0 by simp [value],mul_zero,add_zero,noise,phase,even,
    Nat.cast_zero,mul_zero,neg_pow_of_even 1 even,one_pow,pow_zero] at hit
  have pos : 0<p.scale.r := lt_trans zero_lt_one p.scale.big
  apply bad
  refine mul_left_cancel₀ (pow_pos pos (p.b*([true]++List.replicate m false).length)).ne' ?_
  rw [turn] at hit
  linear_combination -hit+p.sight_eq-
    p.scale.r^(p.b*([true]++List.replicate m false).length)*
      (p.scale.r^p.b)^2*p.horizon_eq fire

end MatrixMortality.Echo.Beacon
