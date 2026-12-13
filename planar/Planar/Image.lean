import Planar.Sight

/-! # No compatible prefix is excluded: real side -/

namespace Planar.Sieve.Cell
open Mortality Tape Spell
noncomputable section

/-- The current point lies both in a digit window and in a prefix image. -/
structure Match (l : Lens) (d : Int) (t : R) (w : List Bool) (x : R) : Prop where
  small : |d|≤450
  bounded : |t|≤2000
  short : w.length≤42
  hit : l.place (d+grain*t)=l.read w x
  inside : Inside x
  low : pole ∣ x ∨ pole ∣ x-1

variable {l : Lens} {d : Int} {t : R} {w : List Bool} {x : R}

private theorem sandwich {u v a b : R}
    (hx : Inside x) (left : a≤grid*u ∧ grid*u≤b) (right : a≤grid*v ∧ grid*v≤b) :
    a≤grid*mix u v x ∧ grid*mix u v x≤b := by
  have pos := sub_nonneg.mpr hx.2
  unfold mix
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right left.1 pos,
    mul_le_mul_of_nonneg_right right.1 hx.1],
    by linarith only [mul_le_mul_of_nonneg_right left.2 pos,mul_le_mul_of_nonneg_right right.2 hx.1]⟩

theorem Match.interval (h : Match l d t w x) :
    lower (min (trace w).a.r (trace w).b.r)≤d ∧ d≤upper (max (trace w).a.r (trace w).b.r) := by
  have len : (w.length:R)≤42 := by exact_mod_cast h.short
  let lo := min (trace w).a.r (trace w).b.r
  let hi := max (trace w).a.r (trace w).b.r
  have endpt {s : Shadow} {u : R} (f : s.Fits u (5*w.length)) (a : lo≤s.r) (b : s.r≤hi) :
      lo-3000000≤grid*u ∧ grid*u≤hi+3000000 := by
    have p := abs_le.mp f.real
    exact ⟨by linarith only [p.1,len,Int.cast_le (R := R) |>.mpr a],
      by linarith only [p.2,len,Int.cast_le (R := R) |>.mpr b]⟩
  have box := sandwich h.inside (endpt (image l w).1 (min_le_left ..) (le_max_left ..))
    (endpt (image l w).2 (min_le_right ..) (le_max_right ..))
  rw [← l.endpoints,← h.hit] at box
  exact find h.small (l.window h.bounded h.small) box.1 box.2

/-- The possible endpoint and the image of the inverse reflection lie in one tiny interval. -/
def Tight (l : Lens) (x : R) := |grid*(x-l.origin)|≤1000000

theorem Match.opened (h : Match l d t w x) (near : Tight l x) : ¬(trace w).shut := by
  obtain ⟨lo,hi⟩ := image l w
  have a := l.in_read w (x := 0) ⟨le_rfl,zero_le_one⟩
  have b := l.in_read w (x := 1) ⟨zero_le_one,le_rfl⟩
  have fit := (lo.blend hi (center_fits l) a b center_ok).real
  rw [← l.endpoints] at fit
  have slope : |l.read w 1-l.read w 0|≤1 := by
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]
  have gap : |grid*(l.read w x-l.read w l.origin)|≤1000000 := by
    rw [show (grid:R)*(l.read w x-l.read w l.origin) =
        (l.read w 1-l.read w 0)*(grid*(x-l.origin)) by
          rw [l.endpoints w x,l.endpoints w l.origin]; unfold mix; ring,abs_mul]
    exact (mul_le_mul_of_nonneg_right slope (abs_nonneg _)).trans (by rw [one_mul]; exact near)
  have len : (w.length:R)≤42 := by exact_mod_cast h.short
  have err := abs_le.mp fit
  have far := abs_le.mp gap
  let u := ((trace w).a.blend (trace w).b center).r
  have low : ((u-5000000:Int):R)-3000000 ≤ grid*l.place (d+grain*t) := by
    rw [h.hit,Int.cast_sub]
    unfold u
    norm_num [grid] at err far ⊢
    linarith only [err.1,far.1,len]
  have high : grid*l.place (d+grain*t) ≤ ((u+5000000:Int):R)+3000000 := by
    rw [h.hit,Int.cast_add]
    unfold u
    norm_num [grid] at err far ⊢
    linarith only [err.2,far.2,len]
  have box := find h.small (l.window h.bounded h.small) low high
  exact fun bad => (not_lt.mpr (box.1.trans box.2)) (of_decide_eq_true bad)

end
end Planar.Sieve.Cell
