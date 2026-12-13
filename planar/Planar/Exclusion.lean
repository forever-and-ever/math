import Planar.Image

/-! # No compatible prefix is excluded: local side -/

namespace Planar.Sieve.Cell
open Mortality Tape Spell
noncomputable section

variable {l : Lens} {d : Int} {t : R} {w : List Bool} {x : R}

private theorem alike {u v : R} (h : pole^(w.count false) ∣ v-u)
    (low : pole ∣ x ∨ pole ∣ x-1) :
    pole^(w.count false+1) ∣ mix u v x-u ∨ pole^(w.count false+1) ∣ mix u v x-v := by
  rw [pow_succ]
  rcases low with a|b
  · exact .inl (by rw [mix,add_sub_cancel_left]; exact mul_dvd_mul h a)
  · exact .inr (by rw [show mix u v x-v=(v-u)*(x-1) by unfold mix; ring]
                   exact mul_dvd_mul h b)

private theorem stored {i k : Nat} {u y : R} {e : R} {s : Shadow} {g : Int}
    (a : s.Fits u e) (b : pole^i ∣ y-u)
    (c : pole^k ∣ y-g) (ik : k ≤ i) (top : k≤22) :
    (s.m-g)%P^k=0 := by
  have v := (pow_dvd_pow pole ik).trans b
  have r := (pow_dvd_pow pole top).trans a.residue
  have z : pole^k ∣ ((s.m-g:Int):R) := by
    rw [Int.cast_sub,show (s.m:R)-g=y-g-(y-u)-(u-s.m) by ring]
    exact dvd_sub (dvd_sub c v) r
  exact Int.emod_eq_zero_of_dvd (integral_dvd z)

theorem Match.possible (h : Match l d t w x) {e : Int} (how : e=d ∨ (e=0 ∧ w.count false<8)) :
    ¬(trace w).misses (w.count false) e := by
  let k := min (w.count false+1) 22
  have small : k≤w.count false+1 := min_le_left ..
  have top : k≤22 := min_le_right ..
  have c : pole^k ∣ l.read w x-↑(center.m+pitch.m*e) := by
    rw [← h.hit,Int.cast_add,Int.cast_mul]
    have here := (pow_dvd_pow pole top).trans (l.align t d)
    rcases how with rfl|⟨rfl,lt⟩
    · exact here
    · have more : pole^8 ∣ (pitch.m:R) :=
        (dvd_sub_right l.scale_low).mp ((pow_dvd_pow pole (show 8≤22 by decide)).trans
          (pitch_fits l).residue)
      have higher := dvd_mul_of_dvd_left ((pow_dvd_pow pole (show k≤8 by omega)).trans more) (d:R)
      rw [Int.cast_zero,mul_zero,add_zero]
      rw [← sub_sub] at here
      exact (dvd_sub_left higher).mp here
  have ends := alike (w := w) (l.divisible w) h.low
  rw [← l.endpoints] at ends
  rcases ends with a|b
  · have left := stored (image l w).1 a c small top
    unfold k at left
    simp [misses,left]
  · have right := stored (image l w).2 b c small top
    unfold k at right
    simp [misses,right]

theorem Match.allowed (h : Match l d t w x) : ¬(trace w).reject (w.count false) := by
  obtain ⟨lo,hi⟩ := h.interval
  simp only [reject,Bool.or_eq_true,decide_eq_true_eq]
  rintro (bad|test)
  · exact (not_lt.mpr (lo.trans hi)) bad
  · split at test
    · next small => exact h.possible (.inr ⟨rfl,small⟩) test
    · obtain ⟨same,no⟩ := Bool.and_eq_true _ _ |>.mp test
      exact h.possible (.inl (le_antisymm lo (hi.trans (eq_of_beq same).ge))) no

end
end Planar.Sieve.Cell
