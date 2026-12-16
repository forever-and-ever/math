import MatrixMortality.ReturnWindow

/-!
# Distinguishing later returns from a reflection

The aligned word tests equality to one through degree seven. Every
wait beyond three leaves a nonzero error within that window, even in
the case where the sixth coefficient cancels.
-/

namespace MatrixMortality.ReturnHinge

variable {q t d z x y : ℚ} {s : Place q} {p : Hinge}

theorem Reads.separate {n : ℕ} {a : ℚ} (hq : q ≠ 0)
    (nz : a ≠ 0) (inv : a⁻¹ ∈ s.ring) (h : Reads s (n+1) x (q^n*a)) :
    ¬ Reads s (n+1) x 0 := by
  intro low
  have rem := h.symm.trans low
  have small : Reads s (n+1) (q^n*a) (q^n*0) := by simpa using rem
  have line := (Reads.cancel (m := n) (n := 1) hq s.ring.zero_mem small).symm
  have unit := (line.mul (Reads.exact_of inv)).alter (mul_inv_cancel₀ nz)
  exact unit.unit.1 (zero_mul _)

/-- Possible deviations from the value one at waits four and later. -/
def Fault (s : Place q) (y : ℚ) :=
  Reads s 7 y (q^6*(-1/2)) ∨ Reads s 7 y (q^6*(-1/4)) ∨
  Reads s 8 y (q^7*1) ∨ Reads s 8 y (q^7*(1/2))

theorem Fault.visible (h : Fault s y) (hq : q ≠ 0) : ¬ Reads s 8 y 0 := by
  intro low
  rcases h with h|h|h|h
  · exact h.separate (n := 6) hq
      (by norm_num) (by norm_num) (low.lower (by decide))
  · exact h.separate (n := 6) hq (by norm_num) (by norm_num)
      (low.lower (by decide))
  · exact h.separate (n := 7) hq one_ne_zero (by simp) low
  · exact h.separate (n := 7) hq (by norm_num) (by norm_num) low

theorem Fault.hidden (h : Fault s y) : Reads s 6 y 0 := by
  have half : (1:ℚ)/2 ∈ s.ring := by simpa only [one_div] using s.half
  have quarter : (-1:ℚ)/4 ∈ s.ring := by
    rw [show (-1:ℚ)/4= -(2⁻¹*2⁻¹) by norm_num]
    exact s.ring.neg_mem (s.ring.mul_mem s.half s.half)
  rcases h with h|h|h|h
  · exact h.coarsen (by decide)
      ⟨s.ring.zero_mem,_,s.ring.neg_mem half,by ring⟩
  · exact h.coarsen (by decide) ⟨s.ring.zero_mem,_,quarter,by ring⟩
  · exact h.coarsen (by decide) ⟨s.ring.zero_mem,_,s.small,by ring⟩
  · exact h.coarsen (by decide)
      ⟨s.ring.zero_mem,_,s.ring.mul_mem s.small half,by ring⟩

theorem Near.fourth (h : Near s x) (u : p.Tuned s) (f : p.Focus t d) :
    Fault s (p.upper x 3/p.lower x 3) := by
  have neg : Reads s 1 (-q) 0 :=
    ⟨s.ring.zero_mem,-1,by simp,by ring⟩
  rcases h with h|h|h|h|h|h
  · exact .inl ((u.fourth f (h.lower (by decide))).alter (by ring))
  · exact .inl ((u.fourth f (h.coarsen (by decide) neg)).alter (by ring))
  · have one := u.fourth_fine f s.ring.zero_mem (h.alter (by ring))
    exact .inr (.inr (.inl (one.alter (by ring))))
  · have less := u.fourth_fine f (s.ring.neg_mem s.ring.one_mem) (h.alter (by ring))
    exact .inr (.inr (.inr (less.alter (by ring))))
  · exact .inr (.inl ((u.fourth f (h.lower (by decide))).alter (by ring)))
  · have half : (1:ℚ)/2 ∈ s.ring := by simpa only [one_div] using s.half
    have low : Reads s 1 x (1/2) := h.coarsen (by decide)
      ⟨half,_,s.ring.neg_mem (s.ring.mul_mem s.half s.half),by ring⟩
    exact .inr (.inl ((u.fourth f low).alter (by ring)))

theorem Mouth.distance (m : Mouth s t d) (hq : q ≠ 0) (hz : z ∈ s.ring)
    (nz : t+d-z ≠ 0) : ¬ Reads s 7 (d/(t+d-z)) 0 := by
  intro cleared
  have val := s.ring.sub_mem (s.ring.add_mem m.origin.integral m.gain.integral) hz
  have bad : Reads s 7 d 0 := by
    simpa only [div_mul_cancel₀ _ nz,zero_mul] using cleared.mul (Reads.exact_of val)
  exact (m.gain.lower (show 7 ≤ 8 by decide)).separate (n := 6) hq (by norm_num) s.half bad

end MatrixMortality.ReturnHinge
