import MatrixMortality.Pendulum.Door
import MatrixMortality.Pendulum.Extinction

/-!
# Equal-length scores

The silent table appends as many cells as the original but never marks
them. We follow a silent score by pairs of zero waits. This advances
the input clock without moving the output clock.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock
variable (p : Beacon)

/-- The same period without firings. -/
def mute : Beacon := ⟨p.period,p.pos,p.even,fun _ => none,by simp⟩

theorem mute_marks (j : ℕ) (xs : List Bool) :
    p.marks p.r (p.mute.sent j xs)=0 := by
  induction xs generalizing j with
  | nil => simp [sent,marks,value]
  | cons x xs ih =>
    rw [sent,marks_append,ih]
    cases x <;> simp [output,mute]

/-- Number of input cells covered by one padded score. -/
def extent (w : List Bool) := (8*p.period+8)*w.length

/-- Number of commits in one padded score. -/
def width (w : List Bool) := p.b*p.extent w

/-- Output delay of the binary construction. -/
def lag (w : List Bool) := 3*p.width w+3*p.periodSize

/-- Initial output multiplier. -/
def boost (w : List Bool) := p.r^p.lag w

/-- A silent reading with enough zero waits to fill the width. -/
def sleeve (w : List Bool) :=
  p.mute.score 0 w ++ List.replicate (p.width w-p.b*w.length) 0

theorem length_le (w : List Bool) : w.length≤p.extent w :=
  le_mul_of_one_le_left (by omega) (by omega : 1≤8*p.period+8)

theorem width_le (w : List Bool) : p.b*w.length≤p.width w :=
  Nat.mul_le_mul_left _ (p.length_le w)

theorem width_even (w : List Bool) : p.width w%2=0 := by
  have e : (8*p.period+8)%2=0 := by omega
  rw [width,extent,Nat.mul_mod,Nat.mul_mod (8*p.period+8),e]
  simp

theorem sleeve_length (w : List Bool) : (p.sleeve w).length=p.width w := by
  rw [sleeve,List.length_append,List.length_replicate,score_length]
  exact Nat.add_sub_of_le (p.width_le w)

theorem sleeve_sum (w : List Bool) : (p.sleeve w).sum=p.b*(p.mute.sent 0 w).length := by
  rw [sleeve,List.sum_append,List.sum_replicate,smul_eq_mul,mul_zero,add_zero,score_sum]
  rfl

theorem sleeve_open {w : List Bool} (live : w≠[]) : p.Opens (p.sleeve w) :=
  (p.mute.opens_score live).extend _

theorem sleeve_small (w : List Bool) : ∀ a ∈ p.sleeve w, a≤2*p.b := by
  intro a mem
  rcases List.mem_append.mp mem with left|right
  · exact p.mute.score_small 0 w a left
  · simp at right
    omega

theorem sleeve_value (r : ℚ) (w : List Bool) :
    value r (p.sleeve w)=value r (p.mute.score 0 w) := by
  rw [sleeve,value_append,value_zeros,mul_zero,add_zero]

theorem sleeve_gain (w : List Bool) : gain p.r (p.sleeve w)=p.r^(p.sleeve w).sum := by
  have even : (p.sleeve w).sum%2=0 := by
    rw [sleeve_sum,Nat.mul_mod,sent_even]; simp
  rw [gain,sleeve_length,neg_pow_of_even 1 (p.width_even w),neg_pow_of_even p.r even,
    one_pow,one_mul]

theorem sleeve_pulse {w : List Bool} (aligned : p.period∣w.length) :
    (p.b:ℚ)*pulse p.r (p.sleeve w)=(p.r^(p.sleeve w).sum-1)*p.bias p.r := by
  have e : w.length%2=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (Nat.dvd_of_mod_eq_zero p.even) aligned)
  have even : (p.width w-p.b*w.length)%2=0 := by
    have base := p.width_even w
    have low : p.b*w.length%2=0 := by rw [Nat.mul_mod,e]; simp
    omega
  have prop := (p.mute.score_cycle p.scale (xs := w) aligned).2
  change (p.b:ℚ)*pulse p.r (p.mute.score 0 w) =
    (p.r^(p.mute.score 0 w).sum-1)*p.bias p.r+p.marks p.r (p.mute.sent 0 w) at prop
  rw [mute_marks,add_zero] at prop
  rw [sleeve,pulse_append,(pulse_even p.r even).1,mul_zero,add_zero,
    List.sum_append,List.sum_replicate,smul_eq_mul,mul_zero,add_zero]
  exact prop

theorem sleeve_cost {w : List Bool} (aligned : p.period∣w.length) :
    value p.r (p.sleeve w)=(1-p.r^(p.b*w.length))*p.mute.readout p.scale 0+
      p.marks p.r w := by
  rw [sleeve_value]
  exact (p.mute.score_cycle p.scale (xs := w) aligned).1

theorem sleeve_blank (n : ℕ) :
    (p.sleeve (List.replicate n false)).sum=p.b*(2*p.period*n) := by
  rw [sleeve_sum,sent_blank,List.length_replicate]
  rfl

theorem blank_length (w : List Bool) : p.width (List.replicate w.length false)=p.width w :=
  by simp [width,extent]

end MatrixMortality.Echo.Beacon
