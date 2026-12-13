import Planar.Leading

/-! # A local Laurent sum cannot hide a large real tail -/

namespace Planar.Sieve.Calendar
open Mortality Tape
noncomputable section

/-- An integer polynomial of coefficient mass at most n, evaluated at z in R. -/
inductive Cost (z : R) : R → Int → Prop
  | literal (d : Int) : Cost z d |d|
  | delay {x n} : Cost z x n → Cost z (z*x) n
  | add {x y n m} : Cost z x n → Cost z y m → Cost z (x+y) (n+m)
  | relax {x n m} : Cost z x n → n≤m → Cost z x m

variable {z u v : R} {n m : Int}

theorem Cost.shift (h : Cost z u n) (k : Nat) : Cost z (z^k*u) n := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',mul_assoc]; exact ih.delay

theorem Cost.cap (le : |z|≤1) (h : Cost z u n) : |u|≤(n:R) := by
  induction h with
  | literal d => rw [Int.cast_abs]
  | delay _ ih =>
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right le (abs_nonneg _)).trans (by rw [one_mul]; exact ih)
  | add _ _ a b =>
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add a b)
  | relax _ small ih => exact ih.trans (Int.cast_le.mpr small)

theorem Cost.strip (h : Cost z u n) : ∃ d : Int, ∃ y : R, u=d+z*y ∧ |d|≤n ∧ Cost z y n := by
  induction h with
  | literal d =>
    have t : Cost z 0 0 := by simpa using Cost.literal (z := z) 0
    exact ⟨d,0,by ring,le_rfl,t.relax (abs_nonneg d)⟩
  | delay h ih =>
    obtain ⟨d,_,_,lo,_⟩ := ih
    exact ⟨0,_,by simp,by simpa using (abs_nonneg d).trans lo,h⟩
  | add _ _ a b =>
    obtain ⟨d,x,rfl,hi,left⟩ := a
    obtain ⟨c,y,rfl,lo,right⟩ := b
    exact ⟨d+c,x+y,by push_cast; ring,(abs_add_le ..).trans (add_le_add hi lo),left.add right⟩
  | relax _ small ih =>
    obtain ⟨d,y,eq,hi,tail⟩ := ih
    exact ⟨d,y,eq,hi.trans small,tail.relax small⟩

/-- Clear negative powers. If the result was integral at the coding
prime, every discarded coefficient had to vanish as an integer. -/
theorem Cost.clear (nz : z≠0) (low : pole ∣ z) {k : Nat}
    (h : Cost z (z^k*u) n) (bound : n≤1000) : Cost z u n := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨d,x,eq,small,next⟩ := h.strip
    rw [pow_succ',mul_assoc] at eq
    have div := (dvd_add_left (dvd_mul_of_dvd_left low x)).mp
      (show pole ∣ d+z*x by rw [← eq]; exact dvd_mul_of_dvd_left low _)
    obtain ⟨m,hit⟩ := integral_dvd (k := 1) (d := d) (by simpa using div)
    have : d=51859*m := hit
    have abs := abs_le.mp small
    obtain rfl : d=0 := by omega
    rw [Int.cast_zero,zero_add] at eq
    exact ih ((mul_left_cancel₀ nz eq).symm ▸ next)

/-- Cost after allowing one arbitrary Laurent shift. -/
def Funded (z : R) (x : Rat) (n : Int) :=
  ∃ k : Nat, ∃ y : R, (z:Rat)^k*x=y ∧ Cost z y n

theorem Funded.cap {d : Int} {x : Rat} (nz : z≠0) (low : pole ∣ z) (le : |z|≤1)
    (h : Funded z x n) (small : n≤800) (digit : |d|≤100)
    (eq : x=↑((d:R)+z*u)) : |u|≤1000 := by
  obtain ⟨k,y,h,price⟩ := h
  rw [eq] at h
  have line : z^k*(d+z*u)=y := Subtype.ext (by simpa only [Subring.coe_mul,Subring.coe_pow] using h)
  rw [← line] at price
  have pulse := price.clear nz low (by omega)
  have plain := pulse.add (Cost.literal (z := z) (-d))
  rw [Int.cast_neg,add_right_comm,add_neg_cancel,zero_add] at plain
  have hit := Cost.clear (u := u) (k := 1) nz low (by rw [pow_one]; exact plain)
    (by rw [abs_neg]; omega)
  exact (hit.cap le).trans (by exact_mod_cast (show n+|-d|≤(1000:Int) by rw [abs_neg]; omega))

end
end Planar.Sieve.Calendar
