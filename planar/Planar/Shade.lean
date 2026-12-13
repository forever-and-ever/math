import Planar.Etch

/-! # Uniform bounds for finite and periodic fields -/

namespace Planar.Sieve
open Mortality Tape
noncomputable section

section
variable {x y a b c : R}

theorem cap_add (hx : |x|≤a) (hy : |y|≤b) (h : a+b≤c) : |x+y|≤c :=
  (abs_add_le x y).trans ((add_le_add hx hy).trans h)

theorem cap_sub (hx : |x|≤a) (hy : |y|≤b) (h : a+b≤c) : |x-y|≤c := by
  rw [sub_eq_add_neg]
  exact cap_add hx (by rw [abs_neg]; exact hy) h

theorem cap_mul (hx : |x|≤a) (hy : |y|≤b) (h : a*b≤c) : |x*y|≤c := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans h

theorem cap_one : |(1:R)|≤1 := (abs_one ..).le

theorem cap_pow (n : Nat) : |grain^n|≤1 := by
  rw [abs_of_pos (pow_pos grain_pos _)]
  exact pow_le_one₀ grain_pos.le grain_le

theorem damp {k : Nat} (n : 0<k) (hx : |x|≤a) (h : a≤1000000000) :
    |grain^k*x|≤1 := by
  rw [abs_mul,abs_of_pos (pow_pos grain_pos _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (hx.trans h) (pow_pos grain_pos _).le).trans (faint n)

theorem fade (hx : |x|≤a) (h : a≤1000000000) : |grain*x|≤1 := by
  simpa only [pow_one] using damp (k := 1) (by decide) hx h

theorem cap_ratio {u : IsUnit y} (hx : |x|≤a) (hy : 1≤2*|y|) (h : 2*a≤b) :
    |ratio x u|≤b := by
  have id : |ratio x u| * |y|=|x| := by rw [← abs_mul,restore]
  linarith only [mul_le_mul_of_nonneg_left hy (abs_nonneg (ratio x u)),id,hx,h]

end

/-- A prefix of n ones. -/
def stripe : Nat → R → R
  | 0,t => t
  | n+1,t => 1+grain*stripe n t

theorem stripe_bound {t : R} (h : |t|≤2) (n : Nat) : |stripe n t|≤2 := by
  induction n with
  | zero => exact h
  | succ n ih => exact cap_add cap_one (fade ih (by norm_num)) (by norm_num)

theorem digits_bound {a : List Int} (h : ∀ x ∈ a, |x|≤1) : |digits a|≤2 := by
  induction a with
  | nil => simp [digits]
  | cons x a ih =>
    have v : |(x:R)|≤1 := by exact_mod_cast h x (List.mem_cons_self ..)
    exact cap_add v (fade (ih (fun d k => h d (List.mem_cons_of_mem _ k))) (by norm_num)) (by norm_num)

end
end Planar.Sieve
