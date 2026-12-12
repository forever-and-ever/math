import MatrixMortality.Pendulum.Seed

/-! # The two remaining clocks after the initialization -/

namespace MatrixMortality.Echo.Beacon.Seed
open RationalBlock

variable {p : Beacon} (v : Seed p)

theorem pending_room : 3*p.period≤v.pending.length := by
  rw [pending,List.length_append,List.length_append,List.length_replicate,add_mul]
  omega

theorem pending_iff : p.Extinct 0 v.pending ↔ p.Extinct 0 v.bits := by
  rw [pending,p.sent_iff _ v.extended_sync]
  have diff : p.period ∣ p.extent v.bits-v.bits.length :=
    Nat.dvd_sub (by rw [← v.extended_length]; exact v.extended_sync) v.sync
  obtain ⟨k,eq⟩ := diff
  have ev : v.bits.length%2=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (Nat.dvd_of_mod_eq_zero p.even) v.sync)
  rw [extended,eq,mul_comm p.period,p.blank_tail _ _ _ (by rwa [zero_add])]

theorem first_toll : p.toll v.first=0 := by
  rw [first,toll,v.base_opens.debt_pulse.1,v.base_opens.debt_pulse.2,
    base,sleeve_gain,neg_mul,p.sleeve_pulse v.blank_sync,neg_add_cancel]

theorem first_speed : p.speed v.first=p.r^v.base.sum := by
  rw [first,v.base_opens.debt_pulse.2,base,sleeve_gain]

theorem middle_gain : gain p.r v.middle = p.r^(p.b*(p.sent 0 v.extended).length) := by
  have even : v.extended.length%2=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (Nat.dvd_of_mod_eq_zero p.even) v.extended_sync)
  rw [middle,(v.middle_opens.move_pulse (by decide : 3≤3)).2,score_gain,
    neg_pow_of_even 1 even,one_pow,one_mul]

theorem middle_pulse :
    -(p.b:ℚ)*pulse p.r v.middle+(gain p.r v.middle-1)*p.bias p.r=
      -p.marks p.r (p.sent 0 v.extended) := by
  have eq := (p.score_cycle p.scale v.extended_sync).2
  rw [score_sum] at eq
  rw [v.middle_gain,middle,(v.middle_opens.move_pulse (by decide : 3≤3)).1]
  linear_combination -eq

theorem launch_toll :
    p.toll v.launch= -p.r^v.base.sum*p.marks p.r (p.sent 0 v.extended) := by
  have zero : -(p.b:ℚ)*pulse p.r v.base+(gain p.r v.base-1)*p.bias p.r=0 := by
    rw [base,sleeve_gain,neg_mul,p.sleeve_pulse v.blank_sync,neg_add_cancel]
  rw [launch,toll_append,zero,mul_zero,add_zero,toll_append,
    v.first_toll,v.first_speed,v.middle_pulse]
  ring

theorem launch_speed : p.speed v.launch=p.r^(v.base.sum+p.b*(p.sent 0 v.extended).length+
    v.base.sum) := by
  rw [launch,speed_append,speed_append,v.first_speed,v.middle_gain,base,sleeve_gain,
    pow_add,pow_add]

theorem launch_aligned : 2*p.b ∣ v.base.sum+p.b*(p.sent 0 v.extended).length+v.base.sum := by
  have ev := Nat.dvd_of_mod_eq_zero (p.sent_even 0 v.extended)
  have left : 2*p.b ∣ v.base.sum :=
    by
      rw [v.base_sum,mul_comm p.b]
      exact mul_dvd_mul_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact dvd_add (dvd_add left (by rw [mul_comm p.b]; exact mul_dvd_mul_right ev _)) left

theorem load_input :
    v.Y*p.toll v.launch= -p.r^v.launch.length*p.marks p.r v.pending := by
  rw [launch_toll,pending,marks_append,marks_append,marks_blank,marks_blank,mul_zero,
    add_zero,zero_add,List.length_replicate,launch_length]
  have switch : p.lag v.bits+v.base.sum=3*p.width v.bits+p.b*((3+v.padding)*p.period) := by
    rw [v.base_sum,lag,periodSize]; ring
  have powers := congrArg (p.r^·) switch
  rw [pow_add,pow_add] at powers
  unfold Y boost
  linear_combination -p.marks p.r (p.sent 0 v.extended)*powers

theorem load_output :
    v.Y*p.speed v.launch=p.r^v.launch.length*p.r^(p.b*v.pending.length) := by
  rw [launch_speed,launch_length,Y,boost,← pow_add,← pow_add,pending,
    List.length_append,List.length_append,List.length_replicate,List.length_replicate,
    lag,periodSize,v.base_sum]
  congr 1
  ring

theorem launch_iff (ks : List ℕ) :
    p.Hit v.m v.Y (v.launch++ks) ↔ p.Match p.scale 0 v.pending ks 0 := by
  rw [Hit,charge_append,toll_append,v.launch_charge,mul_add v.Y,v.load_input,← mul_assoc v.Y,
    v.load_output,Match,value_append]
  simp only [value,Nat.cast_zero,mul_zero,add_zero,pow_zero,mul_one,noise,phase,Nat.zero_mod]
  have nz := pow_ne_zero v.launch.length p.nonzero
  constructor
  · intro h
    refine mul_left_cancel₀ nz ?_
    linear_combination h
  · intro h
    linear_combination p.r^v.launch.length*h

end MatrixMortality.Echo.Beacon.Seed
