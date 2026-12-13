import Planar.ParserSoundness

/-! # Digit deletion and the alternative write operation -/

namespace Planar.Sieve
open Mortality Tape
noncomputable section

theorem narrow_int {d : Int} (h : pole ∣ (d:R)) (small : -1000≤d ∧ d≤1000) : d=0 := by
  obtain ⟨k,eq⟩ := integral_dvd (d := d) (k := 1) (by simpa using h)
  have : d=51859*k := eq
  omega

namespace Lens
open Spell
variable (l : Lens)

/-- Translation made by the alternative spelling after consuming a zero. -/
def pen := 1+grain*l.tint

theorem print_zero (t : R) : l.read zero (l.place t)=l.place (grain*t) := by
  rw [l.zero_shift,place,place]
  ring

theorem print_one (t : R) : l.read one (l.place t)=l.place (1+grain*t) := by
  rw [l.one_shift,l.print_zero,place,place]
  ring

theorem print_mark (t : R) : l.read mark (l.place (t+l.pen))=l.place (grain*t) := by
  rw [l.mark_shift,l.print_zero,place,place,delta,pen]
  ring

private theorem align_zero {d : Int} (small : -451≤d ∧ d≤451) {x t : R}
    (h : l.place (d+grain*t)=l.read zero x) : d=0 ∧ x=l.place t := by
  rw [place,l.zero_shift] at h
  have eq : q^8*(l.gain*d) = q^8*(q^6*(x-l.origin-l.scale*t)) := by
    unfold scale at h ⊢
    unfold grain at h
    linear_combination h
  have nz : q≠0 := ne_of_lt (by linarith only [q_range.2])
  have div : pole ∣ l.gain*d := by
    rw [mul_left_cancel₀ (pow_ne_zero _ nz) eq]
    exact dvd_mul_of_dvd_left (q_pole.trans (dvd_pow_self _ (by decide))) _
  obtain rfl := narrow_int (cancel_unit l.gain_unit div) (by omega)
  refine ⟨rfl,mul_left_cancel₀ grain_ne ?_⟩
  rw [Int.cast_zero] at h
  unfold place
  linear_combination -h

theorem peel {d : Int} (hd : |d|≤450) {x t : R}
    (h : l.place (d+grain*t)=l.read zero x ∨ l.place (d+grain*t)=l.read one x ∨
      l.place (d+grain*t)=l.read mark x) :
    (d=0 ∧ x=l.place t) ∨ (d=1 ∧ x=l.place t) ∨ (d=0 ∧ x=l.place (t+l.pen)) := by
  have small := abs_le.mp hd
  rcases h with plain|one|mark
  · exact .inl (l.align_zero (by omega) plain)
  · have shift : l.place ((↑(d-1:Int):R)+grain*t)=l.read zero x := by
      rw [l.one_shift,place] at one
      rw [place,Int.cast_sub,Int.cast_one]
      linear_combination one
    obtain ⟨eq,move⟩ := l.align_zero (by omega) shift
    exact .inr (.inl ⟨by omega,move⟩)
  · have shift : l.place (d+grain*(t+l.pen))=l.read zero x := by
      rw [l.mark_shift,place,delta] at mark
      rw [place,pen]
      linear_combination mark
    exact .inr (.inr (l.align_zero (by omega) shift))

end Lens

end
end Planar.Sieve
