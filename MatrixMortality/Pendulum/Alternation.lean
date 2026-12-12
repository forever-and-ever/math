import MatrixMortality.Pendulum.Round

/-!
# The alternating sum of a clock

This is evaluation at −1, not at the radix used by the simulation.
Zero alternating sum makes the ordinary score divisible by r+1.
-/

namespace MatrixMortality.Echo
open RationalBlock

theorem value_zeros (r : ℚ) (n : ℕ) : value r (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

theorem alternating (k n : ℕ) :
    value (-1) (List.replicate n k) = if n%2=0 then 0 else k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,value,ih]
    split <;> split <;> first | omega | ring

namespace Beacon
variable (p : Beacon)

theorem clock_alternates (j : ℕ) (x : Bool) : value (-1) (p.clock j x)=0 := by
  have use := p.site j
  have big := p.h_big
  have even := p.even
  have pos := p.pos
  have start := p.head_data j
  have wait := p.early_bit j
  have room := p.enough
  have odd := p.h_even
  have a : value (-1) (p.front j)=(p.front j).sum := by
    unfold front
    split
    · norm_num [value]
    · simp [value_zeros,List.sum_replicate]
  have b : (p.before j)%2=j%2 ∧ (p.after j)%2=j%2 := by
    unfold before after
    omega
  have c : (p.left j).length%2=1 := by have := p.left_length j; omega
  have d : (p.left j ++ p.focus j x).length%2=0 := by
    simp only [List.length_append,focus,List.length_cons,List.length_nil]
    omega
  have fire : value (-1) (p.focus j x)=p.b := by
    simp only [focus,value,Nat.cast_add,Nat.cast_sub (show p.early j≤p.b by omega)]
    ring
  rw [clock,value_append,neg_pow_of_even 1 d,one_pow,value_append,fire,
    neg_pow_of_odd 1 c,one_pow,right,value_append,value_zeros,mul_zero,add_zero,
    value_append,alternating,List.length_replicate,value,value,
    Nat.cast_sub (by omega : 1≤p.b-p.h),Nat.cast_sub (by omega : p.h≤p.b),
    left,value_append,value_zeros,mul_zero,add_zero,value_append,alternating,
    value_append,a,List.length_append,List.length_singleton,value,value,
    Nat.cast_sub (by omega : (p.front j).sum ≤ p.h+1),Nat.cast_add,b.1,b.2]
  rcases (show j%2=0 ∨ j%2=1 by omega) with e|o
  · rw [neg_pow_of_even 1 (by omega : (p.front j).length%2=0),
      neg_pow_of_even 1 (b.2.trans e),e,if_pos rfl]
    push_cast
    ring
  · have z : (p.front j).sum=0 := by
      have h : j%p.period≠0 := by
        intro eq
        have := Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero even)
          (Nat.dvd_of_mod_eq_zero eq))
        omega
      simp [Beacon.front,h,List.sum_replicate]
    rw [neg_pow_of_odd 1 (by omega : (p.front j).length%2=1),
      neg_pow_of_odd 1 (b.2.trans o),pow_succ,neg_pow_of_odd 1 (by omega :
        (p.front j).length%2=1),o,if_neg (by decide : 1≠0),z]
    push_cast
    ring

theorem score_alternates (j : ℕ) (xs : List Bool) : value (-1) (p.score j xs)=0 := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => simp [score,value_append,clock_alternates,ih]

end Beacon
end MatrixMortality.Echo
