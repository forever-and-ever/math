import Planar.Series

/-!
# Isolating a pulse

The least exponent determines the next event. All higher terms
leave an integer multiple of the block base after alignment.
-/

namespace Planar.Sieve.Calendar

/-- The low coefficient of an integral signal. -/
def Low (z : Int) (u : Rat) (d : Int) := ∃ i : Int, u=d+z*(i : Rat)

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
    Low z ((z : Rat)^(x.diff k).atV v*d) 0 := by
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (show 0≤x.atV v-k.atV v-1 by omega)
  refine ⟨z^n*d,?_⟩
  rw [diff_at,show x.atV v-k.atV v=↑(n+1) by omega,zpow_natCast,pow_succ]
  push_cast
  ring

private theorem sum_low {x y : Rat} {d e : Int} (h : Low z x d) (g : Low z y e) :
    Low z (x+y) (d+e) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨u,rfl⟩ := g
  exact ⟨i+u,by push_cast; ring⟩

theorem isolate (h : s.Holds v) {w : List (List Nat)} {a : Series}
    (check : above s k a w=true) :
    Low z (value z v (a.align k)) (count k a) := by
  induction a generalizing w with
  | nil => exact ⟨0,by simp [value,align,count]⟩
  | cons p a ih =>
    obtain ⟨x,d⟩ := p
    change Low z (value z v ((x.diff k,d)::align a k)) _
    rw [value,count]
    by_cases eq : x==k
    · have step : above s k a w=true := by simpa [above,eq] using check
      exact sum_low ⟨0,by rw [eq_of_beq eq,diff_at]; simp⟩ (ih step)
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
