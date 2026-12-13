import Planar.Alphabet

/-! # Swapping two letters and writing a pattern -/

namespace Planar.Sieve.Lens
open Mortality Tape Spell
noncomputable section

variable (l : Lens)

theorem linear (w : List Bool) (x y : R) :
    l.read w (x+y) = l.read w x+(-l.A)^w.count false*(-l.B)^w.count true*y := by
  induction w with
  | nil => simp [read]
  | cons b w ih =>
    cases b <;> simp [read,ih,letter,pow_succ] <;> ring

theorem divisible (w : List Bool) : pole^(w.count false) ∣ l.read w 1-l.read w 0 := by
  have eq := l.linear w 0 1
  rw [zero_add] at eq
  rw [eq,add_sub_cancel_left,mul_one]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_neg.mpr l.A_low) _) _

theorem balanced {w : List Bool} {n : Nat} (h : w.count false=n ∧ w.count true=2*n)
    (x y : R) : l.read w (x+y)=l.read w x+q^n*y := by
  rw [l.linear,h.1,h.2,pow_mul,← mul_pow,neg_sq,neg_mul,l.A_eq,neg_neg]

private theorem swap (x : R) : l.read second x = l.read first x+l.gain := by
  change l.letter true (l.letter false (l.letter true (l.letter false
    (l.read (run 3 ++ run 3) x)))) =
    l.letter false (l.letter true (l.letter true (l.letter false
    (l.read (run 3 ++ run 3) x))))+_
  simp [letter,gain]
  ring

private theorem split (x : R) :
    l.read third x = l.read first x+l.gain*(1+q-l.B*(1+q^2)) := by
  rw [show q= -(l.A*l.B^2) by rw [l.A_eq,neg_neg]]
  simp [third,first,run,read,gain,letter,List.replicate_succ]
  ring

/-- The displacement from the first word to the last, in bit units. -/
def delta := -grain*(1+grain*l.tint)

theorem one_shift (x : R) : l.read one x=l.read zero x+l.scale := by
  simp only [one,zero,join,l.read_append,l.swap]
  rw [l.balanced (w := lead) (n := 8) (by decide)]
  rfl

theorem mark_shift (x : R) : l.read mark x=l.read zero x+l.scale*l.delta := by
  simp only [mark,zero,join,l.read_append,l.split]
  rw [l.balanced (w := lead) (n := 8) (by decide),l.B_eq]
  unfold scale delta
  ring

/-- The fixed point of the zero word. -/
def origin := ratio (l.read zero 0) (grain_unit (dvd_refl _))

theorem origin_eq : l.origin*(1-grain)=l.read zero 0 := restore _ _

theorem zero_shift (x : R) : l.read zero x=l.origin+grain*(x-l.origin) := by
  have h := l.balanced (w := zero) (n := 14) (by decide) 0 x
  rw [zero_add,← l.origin_eq] at h
  rw [h,grain]
  ring

theorem fixed : l.read zero l.origin=l.origin := by rw [l.zero_shift,sub_self,mul_zero,add_zero]

theorem gain_range : 0<l.gain ∧ l.gain<1 := by
  obtain ⟨a,b,c,d⟩ := l.ranges
  exact ⟨sub_pos.mpr ((mul_lt_mul_of_pos_left d a).trans (by rwa [mul_one])),
    sub_lt_self _ (mul_pos a c)⟩

theorem scale_pos : 0<l.scale := by
  have neg : q≠0 := ne_of_lt (by linarith only [q_range.2])
  exact mul_pos (Even.pow_pos (show Even 8 from ⟨4,rfl⟩) neg) l.gain_range.1

theorem origin_in : Inside l.origin := by
  have hi := (l.in_read zero (x := 1) ⟨zero_le_one,le_rfl⟩).2
  have lo := (l.in_read zero (x := 0) ⟨le_rfl,zero_le_one⟩).1
  rw [l.zero_shift] at hi lo
  have pos : 0<1-grain := by linarith only [grain_tiny]
  exact ⟨le_of_mul_le_mul_right (by linarith only [lo]) pos,
    le_of_mul_le_mul_right (by linarith only [hi]) pos⟩

theorem origin_low : pole ∣ l.origin := by
  let x := l.read (zero.drop 5) l.origin
  have eq : l.origin =
      1-l.B*(1-l.B*(1-l.B*(1-l.B*(l.A*(1-x))))) := l.fixed.symm
  rw [eq,show 1-l.B*(1-l.B*(1-l.B*(1-l.B*(l.A*(1-x))))) =
      (1-l.B)*(1+l.B^2)+l.A*((1-x)*l.B^4) by ring]
  exact dvd_add (dvd_mul_of_dvd_left l.B_low _) (dvd_mul_of_dvd_left l.A_low _)

end
end Planar.Sieve.Lens
