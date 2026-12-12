import MatrixMortality.Echo.Tape
import MatrixMortality.Echo.Pulse

/-!
# One period of the clock

Every input cell occupies b commits. The leading pair 2,0 occurs only
at the start of a period; its pulses cancel. At the two data positions
a mark adds b to both waits. All other waits are independent of the bit.
-/

namespace MatrixMortality.Echo.Beacon

variable (p : Beacon)

/-- The two data positions are h and h+1. -/
def h := 4*p.period+12
/-- Commits per bit. -/
def b := 2*p.h+3

theorem h_even : p.h%2=0 := by unfold h; omega
theorem h_big : p.period+8<p.h := by unfold h; omega
theorem b_odd : p.b%2=1 := by unfold b; omega
theorem enough : p.h+3<p.b := by unfold b h; omega
theorem wide : 10<p.b := by unfold b h; omega

/-- Inactive rows still need room for the two unmarked output cells. -/
def place (j : ℕ) := (p.fire (j%p.period)).getD (1-j%2)

/-- Advance the selected transitions by one tick when firing. -/
def early (j : ℕ) := (p.fire (j%p.period)).isSome.toNat

theorem early_bit (j : ℕ) : p.early j<2 := by unfold early; cases Option.isSome _ <;> decide

theorem site (j : ℕ) : p.place j < p.period ∧ (j+p.place j)%2=1 := by
  have large : 1 < p.period := by have := p.pos; have := p.even; omega
  unfold place
  cases eq : p.fire (j%p.period) with
  | none => simp only [Option.getD_none]; omega
  | some z =>
    obtain ⟨bound,odd⟩ := p.safe _ _ eq
    have low : j%p.period%2=j%2 :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero p.even)
    exact ⟨bound,by simp only [Option.getD_some]; omega⟩

/-- Start at the correct polarity. The synchronizer 2,0 is used only once. -/
def front (j : ℕ) : List ℕ :=
  if j%p.period=0 then [2,0] else List.replicate (j%2) 0

theorem head_data (j : ℕ) :
    (p.front j).length ≤ 2 ∧ (p.front j).length%2=j%2 ∧ (p.front j).sum ≤ 2 := by
  unfold front
  split
  · rename_i first
    have zero : j%2=0 := Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.dvd_of_mod_eq_zero p.even) (Nat.dvd_of_mod_eq_zero first))
    simp [zero]
  · simp
    omega

/-- Number of ordinary pulses after the first one and before the triple. -/
def before (j : ℕ) := p.period+p.place j-1
/-- Number after the triple, excluding the endpoint. -/
def after (j : ℕ) := p.period-p.place j-1
/-- A silent wait before the triple. -/
def pause (j : ℕ) := p.h-1-((p.front j).length+1+p.before j)
/-- Silent waits after the endpoint. -/
def pad (j : ℕ) := p.b-(p.h+2+p.after j+1)

theorem counts (j : ℕ) :
    (p.front j).length+1+p.before j+p.pause j + 1 = p.h ∧
    p.pause j%2=0 ∧ p.h+2+p.after j+1+p.pad j=p.b ∧ p.pad j%2=j%2 ∧
    p.before j+1=p.period+p.place j ∧ p.before j+p.after j+2=2*p.period := by
  have := p.site j
  have := p.head_data j
  have := p.even
  have := p.pos
  unfold pause pad before after b h
  omega

/-- Input through the last wait before the triple. -/
def left (j : ℕ) :=
  p.front j ++ [p.h+1-(p.front j).sum] ++ List.replicate (p.before j) p.b ++
    List.replicate (p.pause j) 0

/-- The output pair is inserted by the last two waits in this triple. -/
def focus (j : ℕ) (x : Bool) :=
  [p.b-p.early j,p.b*x.toNat,p.b*x.toNat+p.early j]

/-- Finish the ordinary pulses and commit the end of the word. -/
def right (j : ℕ) :=
  List.replicate (p.after j) p.b ++ [p.b-p.h-1] ++ List.replicate (p.pad j) 0

/-- The whole list of b waits. -/
def clock (j : ℕ) (x : Bool) := p.left j ++ p.focus j x ++ p.right j

theorem left_length (j : ℕ) : (p.left j).length+1=p.h := by
  have := (p.counts j).1
  simp [left]
  omega

theorem clock_length (j : ℕ) (x : Bool) : (p.clock j x).length=p.b := by
  have := p.left_length j
  have := (p.counts j).2.2.1
  simp [clock,focus,right]
  omega

theorem left_sum (j : ℕ) : (p.left j).sum=p.h+1+p.before j*p.b := by
  have := (p.head_data j).2.2
  have := p.h_big
  simp [left,List.sum_replicate]
  omega

theorem clock_sum (j : ℕ) (x : Bool) :
    (p.clock j x).sum=p.b*(p.output j x).length := by
  have := p.enough
  have := p.early_bit j
  have := p.wide
  rw [output_size]
  simp only [clock,List.sum_append,left_sum,focus,right,List.sum_cons,List.sum_nil,
    List.sum_replicate, smul_eq_mul,mul_zero]
  have weight := congrArg (· * p.b) (p.counts j).2.2.2.2.2
  simp only [add_mul,mul_assoc] at weight
  rw [mul_add,mul_left_comm p.b 2 p.period,mul_left_comm p.b 2 x.toNat,
    mul_comm p.b p.period]
  omega

theorem period_clock (j : ℕ) : p.clock (j+p.period) false = p.clock j false := by
  have same : (j+p.period)%2=j%2 := by have := p.even; omega
  simp only [clock,left,focus,right,pause,pad,before,after,early,front,place,
    same,Nat.add_mod_right]

theorem output_even (j : ℕ) (x : Bool) : (p.output j x).length%2=0 := by
  rw [output_size]
  omega

end MatrixMortality.Echo.Beacon
