import MatrixMortality.Plane

/-!
# Inverses made out of positive words

Suppose the available affine maps include two with the same nonzero
intercept and distinct negative slopes. A positive relation on their
slopes suffices to realize both inverses, then a nontrivial translation.
-/

namespace MatrixMortality.Echo
open scoped Matrix

/-- A positive product, up to nonzero scalar, giving z ↦ a z + b. -/
def Motion {α : Type*} (f : α → Plane) (a b : ℚ) := Plays f !![1,0; b,a]

namespace Motion
variable {α : Type*} {f : α → Plane} {a b c d : ℚ}

theorem id (f : α → Plane) : Motion f 1 0 := by
  refine ⟨[],1,one_ne_zero,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem comp (left : Motion f a b) (right : Motion f c d) :
    Motion f (a*c) (b+a*d) := by
  have pair := Plays.mul left right
  have eq : (!![1,0; b,a] : Plane) * !![1,0; d,c] = !![1,0; b+a*d,a*c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]
  rw [eq] at pair
  exact pair

theorem power (h : Motion f a b) (n : ℕ) : ∃ d, Motion f (a^n) d := by
  induction n with
  | zero => exact ⟨0,by rw [pow_zero]; exact id _⟩
  | succ n ih =>
    obtain ⟨d,move⟩ := ih
    rw [pow_succ]
    exact ⟨_,move.comp h⟩

theorem add (left : Motion f 1 b) (right : Motion f 1 d) : Motion f 1 (b+d) := by
  simpa using left.comp right

theorem multiple (h : Motion f 1 b) (n : ℕ) : Motion f 1 (n*b) := by
  induction n with
  | zero => simpa using id f
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul]; exact ih.add h

/-- If the slope can be undone, its sign lets us undo the displacement as well. -/
theorem reverse (h : Motion f a b) (neg : a<0)
    (k : Motion f c d) (balance : a*c=1) : Motion f c (-c*b) := by
  have one := h.comp k
  have two := k.comp h
  rw [balance] at one
  rw [mul_comm c,balance] at two
  have pos : 0<(-a).num := Rat.num_pos.mpr (by linarith)
  let i := (-a).den
  let j := (-a).num.toNat
  have count : a*i+j=0 := by
    have eq : (j:ℚ)=(-a).num := by
      exact_mod_cast Int.toNat_of_nonneg pos.le
    rw [eq,← Rat.mul_den_eq_num]
    unfold i
    ring
  have back := (one.multiple i).add (two.multiple (j-1))
  have size : 1≤j := by unfold j; omega
  rw [Nat.cast_sub size,Nat.cast_one] at back
  have move := back.comp k
  rw [one_mul,one_mul] at move
  convert move using 1
  linear_combination -(d+c*b)*count+i*b*balance

theorem undo (h : Motion f a b) (neg : a<0) (k : Motion f c d)
    {i j : ℕ} (pos : 0< i) (loop : a^i*c^j=1) :
    Motion f a⁻¹ (-a⁻¹*b) := by
  obtain ⟨x,low⟩ := h.power (i-1)
  obtain ⟨y,high⟩ := k.power j
  have close : a*(a^(i-1)*c^j)=1 := by
    rwa [← mul_assoc,← pow_succ',Nat.sub_add_cancel pos]
  have inverse := h.reverse neg (low.comp high) close
  have eq : a^(i-1)*c^j=a⁻¹ := by
    rw [← one_mul (a^(i-1)*c^j),← inv_mul_cancel₀ neg.ne, mul_assoc,close,mul_one]
  rwa [eq] at inverse

theorem conjugate (h : Motion f a b) (inv : Motion f a⁻¹ (-a⁻¹*b))
    (nz : a≠0) (shift : Motion f 1 d) : Motion f 1 (a*d) := by
  have made := h.comp (shift.comp inv)
  rw [one_mul,one_mul,mul_inv_cancel₀ nz] at made
  convert made using 1
  field_simp
  ring

theorem cross (h : Motion f a b) (k : Motion f c b)
    (hi : Motion f a⁻¹ (-a⁻¹*b)) (ki : Motion f c⁻¹ (-c⁻¹*b))
    (ha : a≠0) (hc : c≠0) : Motion f 1 ((a-c)*b) := by
  have made := (h.comp k).comp (hi.comp ki)
  rw [show a*c*(a⁻¹*c⁻¹)=1 by field_simp] at made
  convert made using 1
  field_simp
  ring

end Motion
end MatrixMortality.Echo
