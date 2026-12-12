import Planar.Series

/-!
# Isolating a pulse

The least exponent determines the next event. Clearing the power
also controls the next coefficient, needed when a positive pulse
arrives on a second split.
-/

namespace Planar.Sieve.Calendar

/-- Two coefficients at the front of the signal. -/
def Low (z : Int) (u : Rat) (d : Int) (m : Int) : Prop :=
  ∃ i j : Int, |i| ≤ m ∧ u=d+z*(i+z*(j : Rat))

namespace Series
open Form Region

/-- Sum of coefficients at one formal exponent. -/
def count (k : Form) : Series → Int
  | [] => 0
  | (x,d)::a => (if x==k then d else 0)+count k a

/-- Check that every other exponent is strictly larger on the region. -/
def above (s : Region) (k : Form) : Series → List (List Nat) → Bool
  | [],_ => true
  | (x,_)::a, w =>
    if x==k then above s k a w
    else match w with
      | [] => false
      | i::l => s.proves i ((x.diff k).move (-1)) && above s k a l

variable {z : Int} {v : List Int} {s : Region} {k x : Form}

private theorem higher (d : Int) (h : k.atV v<x.atV v) :
    Low z ((z : Rat)^(x.diff k).atV v*d) 0 |d| := by
  rw [diff_at]
  rcases eq_or_lt_of_le (show k.atV v+1≤x.atV v by omega) with one|many
  · exact ⟨d,0,le_rfl,by rw [show x.atV v-k.atV v=1 by omega]; simp⟩
  · obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le
      (show 0≤x.atV v-k.atV v-2 by omega)
    refine ⟨0,z^n*d,by simp,?_⟩
    rw [show x.atV v-k.atV v=↑(n+2) by omega,zpow_natCast,pow_add]
    push_cast
    ring

private theorem sum_low {x y : Rat} {d e a b : Int} (h : Low z x d a) (g : Low z y e b) :
    Low z (x+y) (d+e) (a+b) := by
  obtain ⟨i,j,hi,rfl⟩ := h
  obtain ⟨u,w,hu,rfl⟩ := g
  exact ⟨i+u,j+w,(abs_add_le _ _).trans (add_le_add hi hu),by push_cast; ring⟩

theorem isolate (h : s.Holds v) {w : List (List Nat)} {a : Series}
    (check : above s k a w=true) :
    Low z (value z v (a.align k)) (count k a) (mass a) := by
  induction a generalizing w with
  | nil => exact ⟨0,0,le_rfl,by simp [value,align,count]⟩
  | cons p a ih =>
    obtain ⟨x,d⟩ := p
    change Low z (value z v ((x.diff k,d)::align a k)) _ _
    rw [value,count,mass]
    by_cases eq : x==k
    · have step : above s k a w=true := by simpa [above,eq] using check
      exact sum_low ⟨0,0,by simp,by rw [eq_of_beq eq,diff_at]; simp⟩ (ih step)
    · cases w with
      | nil => simp [above,eq] at check
      | cons i w =>
        have step : s.proves i ((x.diff k).move (-1)) ∧ above s k a w := by
          simpa [above,eq] using check
        have lt := cert h step.1
        rw [move_at,diff_at] at lt
        rw [if_neg eq]
        exact sum_low (higher d (by omega)) (ih step.2)

end Series
end Planar.Sieve.Calendar
