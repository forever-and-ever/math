import Planar.Blend

/-! # Three spellings in a binary alphabet -/

namespace Planar.Sieve
open Mortality Tape
noncomputable section

namespace Spell

/-- A run of right letters terminated by one left. -/
def run (k : Nat) := List.replicate k true ++ [false]

/-- 40 followed by six copies of 2. -/
def lead := run 4 ++ run 0 ++ run 2 ++ run 2 ++ run 2 ++ run 2 ++ run 2 ++ run 2

/-- Core of the zero word. -/
def first := run 0 ++ run 2 ++ run 3 ++ run 3

/-- Moving one right letter to the front gives the one word. -/
def second := run 1 ++ run 1 ++ run 3 ++ run 3

/-- The second spelling of zero writes the pattern. -/
def third := run 2 ++ run 1 ++ run 3 ++ run 2

/-- Full codewords. -/
def join (w : List Bool) := lead ++ w ++ run 2 ++ run 2

/-- Ordinary zero. -/
def zero := join first

/-- Ordinary one. -/
def one := join second

/-- Zero with a write. -/
def mark := join third

end Spell

namespace Lens
open Spell
variable (l : Lens)

/-- Inverse word, in reading order. -/
def read : List Bool → R → R
  | [],x => x
  | b::bs,x => l.letter b (read bs x)

theorem read_append (w v : List Bool) (x : R) :
    l.read (w++v) x=l.read w (l.read v x) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.cons_append,read,ih,read]

theorem in_letter (b : Bool) {x : R} (h : Inside x) : Inside (l.letter b x) := by
  obtain ⟨lo,hi,blo,bhi⟩ := l.ranges
  cases b
  · have start : Inside (0:R) := ⟨le_rfl,zero_le_one⟩
    simpa [mix,letter,sub_eq_add_neg,mul_add] using
      (Inside.mix (x := l.A) (y := 0) ⟨lo.le,hi.le⟩ start h)
  · have start : Inside (1:R) := ⟨zero_le_one,le_rfl⟩
    have stop : Inside (1-l.B) := ⟨sub_nonneg.mpr bhi.le,sub_le_self _ blo.le⟩
    simpa [mix,letter,sub_eq_add_neg] using Inside.mix start stop h

theorem in_read (w : List Bool) {x : R} (h : Inside x) : Inside (l.read w x) := by
  induction w with
  | nil => exact h
  | cons b w ih => exact l.in_letter _ ih

theorem affine (w : List Bool) (x y t : R) :
    l.read w (mix x y t) = mix (l.read w x) (l.read w y) t := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [read,ih]
    cases b <;> simp only [mix,letter,ite_true,Bool.false_eq_true,ite_false] <;> ring

theorem endpoints (w : List Bool) (t : R) :
    l.read w t=mix (l.read w 0) (l.read w 1) t := by
  rw [← l.affine]
  simp [mix]

/-- The right map toggles the two admissible residues; the left resets them. -/
theorem low (b : Bool) {x : R} (h : pole ∣ x ∨ pole ∣ x-1) :
    pole ∣ l.letter b x ∨ pole ∣ l.letter b x-1 := by
  cases b
  · exact .inl (dvd_mul_of_dvd_left l.A_low _)
  · change pole ∣ 1-l.B*x ∨ pole ∣ 1-l.B*x-1
    rcases h with h|h
    · rw [sub_right_comm (1:R) _ 1,sub_self,zero_sub]
      exact .inr (dvd_neg.mpr (dvd_mul_of_dvd_right h _))
    · rw [show 1-l.B*x=1-l.B-l.B*(x-1) by ring]
      exact .inl (dvd_sub l.B_low (dvd_mul_of_dvd_right h _))

end Lens

end
end Planar.Sieve
