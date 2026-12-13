import Planar.Footage

/-! # A guard one reveals every premature write -/

namespace Planar.Prism
open Mortality Compiler Tape Sieve
noncomputable section

/-- Prepend a finite field to the stream x, biasing all its digits by c. -/
def pack : List Int → R → Int → R
  | [],x,_ => x
  | d::l,x,c => ↑(d+c)+grain*pack l x c

theorem packed (l : List Int) (x : R) : pack l x 0=digits l+grain^l.length*x := by
  induction l with
  | nil => simp [pack,digits]
  | cons d l ih =>
    rw [pack,ih,digits,List.length_cons,pow_succ',add_zero]
    ring

theorem biased (l : List Int) (x y : R) (c : Int) {n : Nat} (fit : l.length≤n) :
    pack l x c+stripe n y=pack l (x+stripe (n-l.length) y) (c+1) := by
  induction l generalizing n with
  | nil => simp [pack]
  | cons d l ih =>
    cases n with
    | zero => simp at fit
    | succ n =>
      rw [List.length_cons,Nat.succ_sub_succ,pack,pack,stripe,
        ← ih (Nat.succ_le_succ_iff.mp fit)]
      push_cast
      ring

variable {l : List Int} {x : R} {c : Int}

theorem pack_bound (fields : Every Mild l) (ok : 0≤c ∧ c≤201) {b : R} (h : |x|≤b)
    (range : 402≤b ∧ b≤2000) : |pack l x c|≤b := by
  induction l with
  | nil => exact h
  | cons d l ih =>
    have v := fields d (List.mem_cons_self ..)
    have bound : |d+c|≤(401:Int) := by rw [abs_le]; unfold Mild at v; omega
    have cap : |(↑(d+c):R)|≤401 := by exact_mod_cast bound
    exact cap_add cap (fade (ih fun a h => fields a (List.mem_cons_of_mem _ h)) (by
      linarith only [range.2])) (by linarith only [range.1])

theorem visible (fields : Every Mild (l++[1])) (ok : 0≤c ∧ c≤201) (x : R) :
    ¬grain^(l++[1]).length ∣ pack (l++[1]) x c := by
  induction l with
  | nil =>
    rw [List.nil_append,List.length_cons,List.length_nil,pow_one,pack]
    intro hit
    have low := grain_dvd.trans ((dvd_add_left (dvd_mul_right _ _)).mp hit)
    have bad := narrow_int low (by omega)
    omega
  | cons d l ih =>
    rw [List.cons_append,List.length_cons,pow_succ',pack]
    intro hit
    have div := (dvd_mul_right _ _).trans hit
    have low := grain_dvd.trans ((dvd_add_left (dvd_mul_right _ _)).mp div)
    have v := fields d (List.mem_cons_self ..)
    have head := narrow_int low (by unfold Mild at v; omega)
    rw [head,Int.cast_zero,zero_add] at hit
    exact ih (fun a h => fields a (List.mem_cons_of_mem _ h))
      ((mul_dvd_mul_iff_left grain_ne).mp hit)

end
end Planar.Prism
