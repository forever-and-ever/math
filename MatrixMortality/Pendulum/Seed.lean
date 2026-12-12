import MatrixMortality.Pendulum.Sleeve

/-! # The three scores used for initialization -/

namespace MatrixMortality.Echo.Beacon
open RationalBlock

/-- A nonempty input whose length spans complete periods. -/
structure Seed (p : Beacon) where
  /-- Encoded program and input. -/
  bits : List Bool
  live : bits ≠ []
  sync : p.period ∣ bits.length

/-- Index the coefficients of the three scores by the input alone. -/
def capital (p : Beacon) (w : List Bool) :=
  let X := p.r^p.width w
  let base := (1-p.r^(p.b*w.length))*p.mute.readout p.scale 0 +
    (X-1)*p.readout p.scale 0
  base+3*(p.r^2-1)+X*(1-p.r^2+p.marks p.r w)+X^2*base

namespace Seed
variable {p : Beacon} (v : Seed p)

/-- Blank strip of the same length as the input. -/
def blanks := List.replicate v.bits.length false
/-- Extend the input with blanks to the chosen width. -/
def extended := v.bits ++ List.replicate (p.extent v.bits-v.bits.length) false
/-- Silent score of the blank strip. -/
def base := p.sleeve v.blanks
/-- First score, including the extrapolated wait. -/
def first := p.debt v.base
/-- Full emission of the padded input, with a shifted first pair. -/
def middle := p.move 3 (p.score 0 v.extended)
/-- Initialization ends with the unmodified silent score of the blank strip. -/
def launch := v.first ++ v.middle ++ v.base
/-- Value of one unit of time at the end of the first score. -/
def X := p.r^p.width v.bits
/-- Cost of the new initial column. -/
def m := p.capital v.bits
/-- Initial output multiplier. -/
def Y := p.boost v.bits
/-- Change in the middle score from the blank period. -/
def delta := 1-p.r^2+p.marks p.r v.bits
/-- Number of blank periods added on each side of the initial emissions. -/
def padding := 2*v.bits.length
/-- Initial emissions separated from the read head by a blank interval. -/
def pending :=
  List.replicate ((3+v.padding)*p.period) false ++ p.sent 0 v.extended ++
  List.replicate (v.padding*p.period) false

theorem Y_pos : 0<v.Y := pow_pos p.positive _

theorem blank_sync : p.period ∣ v.blanks.length := by simpa [blanks] using v.sync

theorem extended_length : v.extended.length=p.extent v.bits := by
  rw [extended,List.length_append,List.length_replicate]
  exact Nat.add_sub_of_le (p.length_le _)

theorem extended_live : v.extended≠[] := by simp [extended,v.live]

theorem extended_sync : p.period ∣ v.extended.length := by
  rw [extended_length]
  exact dvd_mul_of_dvd_right v.sync _

theorem width_sync : p.periodSize ∣ p.width v.bits := by
  rw [periodSize,width,mul_comm p.b,← extended_length]
  exact mul_dvd_mul_right v.extended_sync _

theorem base_opens : p.Opens v.base := by
  have size := List.length_pos_of_ne_nil v.live
  exact p.sleeve_open (by simp [blanks,size.ne'])

theorem middle_opens : p.Opens (p.score 0 v.extended) := p.opens_score v.extended_live

theorem base_length : v.base.length=p.width v.bits := by
  rw [base,blanks,sleeve_length,blank_length]

theorem first_length : v.first.length=p.width v.bits :=
  v.base_opens.debt_length.trans v.base_length

theorem middle_length : v.middle.length=p.width v.bits := by
  rw [middle,v.middle_opens.move_length,score_length,v.extended_length,width]

theorem launch_length : v.launch.length=3*p.width v.bits := by
  rw [launch,List.length_append,List.length_append,first_length,middle_length,base_length]
  omega

theorem launch_entry : Entry v.launch :=
  ((show Entry v.first from ⟨_,rfl⟩).append _).append _

theorem first_small : ∀ a ∈ v.first, a≤2*p.b :=
  fun _ h => debt_small (p.sleeve_small _) h

theorem launch_small : ∀ a ∈ v.launch, a≤2*p.b := by
  intro a mem
  rcases List.mem_append.mp mem with left|right
  · rcases List.mem_append.mp left with one|two
    · exact v.first_small _ one
    · exact move_small (p.score_small 0 _) two
  · exact p.sleeve_small _ _ right

theorem base_sum : v.base.sum=p.b*(v.padding*p.period) := by
  rw [base,blanks,sleeve_blank,padding]
  ring

theorem middle_score :
    value p.r v.middle + (v.X-1)*p.readout p.scale 0 = v.delta := by
  have cost := (p.score_cycle p.scale v.extended_sync).1
  rw [v.extended_length] at cost
  rw [middle,v.middle_opens.move_value (by decide),cost]
  simp only [extended,marks_append,marks_blank,X,width,delta]
  push_cast
  ring

theorem balance :
    v.m = (value p.r v.base+(v.X-1)*p.readout p.scale 0) + 3*(p.r^2-1) +
      v.X*v.delta + v.X^2*(value p.r v.base+(v.X-1)*p.readout p.scale 0) := by
  rw [base,sleeve_cost p v.blank_sync,blanks,marks_blank,List.length_replicate,add_zero]
  rfl

theorem launch_charge : p.charge v.launch=v.m := by
  have left : p.charge v.first =
      value p.r v.base + (v.X-1)*p.readout p.scale 0 + 3*(p.r^2-1) := by
    rw [charge,v.first_length,first,v.base_opens.debt_value]
    unfold X
    ring
  rw [launch,charge_append,charge_append,left,v.first_length,v.middle_length,
    List.length_append,v.first_length,v.middle_length,v.base_length,pow_add,v.balance]
  have eq := v.middle_score
  unfold X at eq ⊢
  linear_combination p.r^(p.width v.bits)*eq

end Seed
end MatrixMortality.Echo.Beacon
