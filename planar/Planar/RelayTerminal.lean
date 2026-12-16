import Planar.RelayTick

/-!
# The terminal digit cannot be forged by a tick polynomial

Strip whole ticks until the off-grid column of the pole is less than
one tick away. The next local comparison would identify zero and one.
-/

namespace Planar.Relay
open Sieve Calendar MatrixMortality ReturnHinge HeptagonalRelay

variable {q x y f : ℚ} {s : Place q} {c : Clock} {L k j : ℕ} {n m d : ℤ}

namespace Tick

variable (t : Tick s c L)
include t

theorem blank (hy : y ∈ s.ring) : Reads s 1 (c.Z*y) 0 := by
  have low : Minor c (c.Z*y) 0 := ⟨⟨y,t.localAt.symm ▸ hy⟩,by simp⟩
  simpa using t.low low

theorem off_grid (p : Price c x n) (cap : n ≤ 40000)
    (lead : Reads s 1 f 1) (off : ¬ (2*L) ∣ j) : x ≠ (q^7)^j*f := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    intro eq
    obtain ⟨e,y,line,bound,tail⟩ := p.strip
    have positive : 0 < j := Nat.pos_of_ne_zero fun z => off (z ▸ dvd_zero _)
    have low : Reads s 1 x 0 := eq.symm ▸ tick_tail positive lead.integral
    have r := t.pay tail
    have erase : Reads s 1 e 0 := by
      rw [show (e:ℚ) = x-c.Z*y by rw [line,add_sub_cancel_right]]
      exact (low.sub (t.blank r.mem)).alter (sub_zero _)
    have limits := abs_le.mp bound
    have zero := t.clear.erase (by omega) erase
    have meet : (q^7)^(2*L)*y = (q^7)^j*f := by
      simpa only [zero,Int.cast_zero,zero_add,t.period] using line.symm.trans eq
    have pos := t.length
    have base : q^7 ≠ 0 := fun h => c.nz (by rw [t.period,h,zero_pow (by omega)])
    rcases lt_or_ge j (2*L) with short|long
    · have hit : (q^7)^(2*L-j)*y = f := by
        refine mul_left_cancel₀ (pow_ne_zero j base) ?_
        rw [← mul_assoc,← pow_add,Nat.add_sub_of_le short.le,meet]
      have bad : Reads s 1 f 0 := hit ▸ tick_tail (by omega : 0 < 2*L-j) r.mem
      exact (bad.symm.trans lead).unit.1 rfl
    · have short : ¬(2*L) ∣ j-2*L := by
        intro divides
        have sum := dvd_add divides (dvd_refl (2*L))
        exact off (by simpa only [Nat.sub_add_cancel long] using sum)
      refine ih (j-2*L) (by omega) tail short ?_
      refine mul_left_cancel₀ (pow_ne_zero (2*L) base) ?_
      rw [meet,← mul_assoc,← pow_add,Nat.add_sub_of_le long]

theorem terminal (num : Price c x n) (den : Price c y m) (minor : Minor c y 1)
    (cap : n + m + m ≤ 40000) (off : ¬(2*L) ∣ j) :
    x/y ≠ 1-rim ((q^7)^j) := by
  let u := (q^7)^j
  have positive := Nat.pos_of_ne_zero (show j ≠ 0 from fun z => off (z ▸ dvd_zero _))
  have zero : Reads s 1 u 0 := by simpa [u] using tick_tail positive s.ring.one_mem
  have low : Reads s 1 (hub u) 1 :=
    (Reads.one.add (zero.pow 2)).alter (by norm_num)
  have front : Reads s 1 y 1 := by simpa using t.low minor
  have one := (front.div low le_rfl one_ne_zero (by simp)).alter (div_one _)
  intro eq
  refine t.off_grid ((num.sub den).sub den) cap one off ?_
  have nz := front.unit.1
  have ne := low.unit.1
  have line : x = (1-rim u)*y := (div_eq_iff nz).mp eq
  rw [line,rim]
  change _ = u*(y/hub u)
  field_simp
  rw [tooth,hub]
  ring

theorem observe (a : Head c k d x y 1600 4800) :
    ∃ v, Meter s 1000000 v ∧ x/y = d+c.Z*v := by
  obtain ⟨u,v,top⟩ := t.quotient a.num a.front (by decide) a.small.le
  obtain ⟨b,r,bot⟩ := t.quotient a.den a.back (by decide) (by decide)
  have small := Cap.mul t.rapid r.size
  have gap : 1/2 ≤ |y| := by
    have line : |y-1| ≤ 1/1000000*4800 := by
      rw [bot,Int.cast_one,add_sub_cancel_left]
      exact small.relax (by norm_num)
    linarith only [abs_le.mp line,le_abs_self y]
  have loc : Reads s 1 y 1 := by simpa using t.low a.back
  have inv : Meter s 2 y⁻¹ := by
    refine ⟨loc.unit.2,?_⟩
    rw [abs_inv,inv_eq_one_div,div_le_iff₀ (by linarith : 0 < |y|)]
    linarith
  have digit : Meter s 100 d := ⟨s.cast _,by exact_mod_cast a.small.le⟩
  refine ⟨_,((v.sub (digit.mul r)).mul inv).relax (by norm_num),?_⟩
  have nz := loc.unit.1
  field_simp
  rw [top,bot,Int.cast_one]
  ring

end Tick
end Planar.Relay
