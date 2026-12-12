import MatrixMortality.Pendulum.Drift

/-!
# A second reading of the same digits

The two middle scores now use the silent table on the input. They
absorb the same change in cost twice. Consequently the induced affine
map has a negative slope, a power of the radix in absolute value.
-/

namespace MatrixMortality.Echo.Beacon.Seed
open RationalBlock

variable {p : Beacon} (v : Seed p)

/-- Two copies of the silent input score with different initial waits. -/
def twin (k : ℕ) := p.move k (p.sleeve v.bits)
/-- The four-score passage. -/
def pivot := v.first ++ v.twin 0 ++ v.twin 3 ++ v.base
/-- Total output time of the four scores. -/
def elapsed := 2*(v.base.sum+(p.sleeve v.bits).sum)
/-- Excess input steps after allowing for the extra shifted copy. -/
def excess := 3*p.width v.bits-v.elapsed

theorem twin_length (k : ℕ) : (v.twin k).length=p.width v.bits :=
  ((p.sleeve_open v.live).move_length k).trans (p.sleeve_length _)

theorem pivot_entry : Entry v.pivot :=
  (((show Entry v.first from ⟨_,rfl⟩).append _).append _).append _

theorem pivot_length : v.pivot.length=4*p.width v.bits := by
  rw [pivot,List.length_append,List.length_append,List.length_append,
    first_length,twin_length,twin_length,base_length]
  omega

theorem pivot_charge : p.charge v.pivot = (1+v.X)*v.m := by
  have cost : value p.r (p.sleeve v.bits)=value p.r v.base+p.marks p.r v.bits := by
    rw [p.sleeve_cost v.sync,base,p.sleeve_cost v.blank_sync,blanks,
      List.length_replicate,marks_blank,add_zero]
  have start := p.sleeve_open v.live
  rw [pivot,charge_append,charge_append,charge_append,
    List.length_append,List.length_append,List.length_append,
    first_length,twin_length,twin_length,base_length,charge,first_length,
    first,v.base_opens.debt_value,twin,twin,
    start.move_value (by decide),start.move_value (by decide),cost,v.balance,delta,X,
    pow_add,pow_add]
  push_cast
  ring

private theorem twin_action {k : ℕ} (small : k≤3) :
    gain p.r (v.twin k)=p.r^(p.sleeve v.bits).sum ∧
    -(p.b:ℚ)*pulse p.r (v.twin k)+(gain p.r (v.twin k)-1)*p.bias p.r=0 := by
  have ⟨timing,g⟩ := (p.sleeve_open v.live).move_pulse small
  rw [twin,g,sleeve_gain,timing,neg_mul,p.sleeve_pulse v.sync,neg_add_cancel]
  exact ⟨rfl,rfl⟩

theorem pivot_toll : p.toll v.pivot=0 := by
  rw [pivot,toll_append,toll_append,toll_append,v.first_toll,
    (v.twin_action (by decide : 0≤3)).2,(v.twin_action (by decide : 3≤3)).2,
    base,neg_mul,sleeve_gain,sleeve_pulse p v.blank_sync]
  ring

theorem pivot_speed : p.speed v.pivot=p.r^v.elapsed := by
  rw [pivot,speed_append,speed_append,speed_append,v.first_speed,
    (v.twin_action (by decide : 0≤3)).1,(v.twin_action (by decide : 3≤3)).1,
    base,sleeve_gain,← pow_add,← pow_add,← pow_add]
  unfold elapsed base
  congr 1
  ring

theorem elapsed_lt : v.elapsed < 3*p.width v.bits := by
  have bound : (p.mute.sent 0 v.bits).length≤(2*p.period+2)*v.bits.length :=
    p.mute.sent_le _ _
  have low : 0<v.bits.length := List.length_pos_of_ne_nil v.live
  have size : 2*(2*p.period*v.bits.length+(p.mute.sent 0 v.bits).length)<
      3*((8*p.period+8)*v.bits.length) := by
    simp only [add_mul,mul_assoc] at bound ⊢
    omega
  rw [elapsed,base,blanks,sleeve_blank,sleeve_sum,width,extent,← mul_add,
    mul_left_comm 2 p.b,mul_left_comm 3 p.b]
  exact Nat.mul_lt_mul_of_pos_left size p.b_pos

theorem excess_pos : 0<v.excess := Nat.sub_pos_of_lt v.elapsed_lt

theorem pivot_ratio : p.ratio v.pivot=v.X*p.r^v.excess := by
  have lt := v.elapsed_lt
  rw [ratio,pivot_speed,pivot_length,X,← pow_add,
    div_eq_iff (pow_ne_zero _ p.nonzero),← pow_add]
  congr 1
  unfold excess
  omega

end MatrixMortality.Echo.Beacon.Seed
