import Planar.Optics

/-! # Integer shadows at two places -/

namespace Planar.Sieve
open Mortality Tape
noncomputable section

/-- Precision of the real calculation. -/
abbrev grid : Int := 1000000000000000000

/-- Simultaneous approximations to one rational number. -/
structure Shadow where
  /-- Multiple of 10⁻¹⁸, nearest integer or a bounded error. -/
  r : Int
  /-- Residue modulo P²². -/
  m : Int

namespace Shadow

/-- Both error bounds are in the coefficient ring. -/
structure Fits (s : Shadow) (x e : R) : Prop where
  real : |grid*x-s.r|≤e
  residue : pole^22 ∣ x-s.m

/-- Left magnitude. -/
def left : Shadow := ⟨338002155720552271,15159520997159614681535054012707939964093063183485696351252571507110281063304959901123932043103536122612⟩

/-- Right magnitude. -/
def right : Shadow := ⟨769229799526578366,39084726353402853331668492299338620007944506893992332575011492291563719382462482489464704559882433175435⟩

theorem multiple {i : Int} (h : P^22 ∣ i) : pole^22 ∣ (i:R) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨r,by rw [Int.cast_mul,Int.cast_pow]⟩

end Shadow

namespace Lens
open Shadow
variable (l : Lens)

private theorem B_close :
    |1000000000000000000*l.B-769229799526578366| ≤ 1 := by
  have := abs_le.mp l.small
  rw [abs_le]
  constructor <;> linarith only [this.1,this.2,l.B_exact]

theorem ranges : 0<l.A ∧ l.A<1 ∧ 0<l.B ∧ l.B<1 := by
  have bound := abs_le.mp l.B_close
  have lo : 7 < 10*l.B := by linarith only [bound.1]
  have sq : 49 < 100*l.B^2 := by nlinarith only [lo,sq_nonneg (10*l.B-7)]
  have pos : 0 < l.B^2*259294 := by linarith only [sq]
  have eq : l.A*(l.B^2*259294)=51859 := by rw [← mul_assoc,l.A_exact]
  exact ⟨pos_of_mul_pos_left (eq.symm ▸ (by norm_num : (0:R)<51859)) pos.le,
    lt_of_mul_lt_mul_right (by rw [eq,one_mul]; linarith only [sq]) pos.le,
    by linarith only [lo],by linarith only [bound.2]⟩

private theorem A_close :
    |1000000000000000000*l.A-338002155720552271|≤3 := by
  have bound := abs_le.mp l.B_close
  have x : (769229799526578365:R)^2 ≤ (1000000000000000000*l.B)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [bound.1]) _
  have y : (1000000000000000000*l.B)^2 ≤ (769229799526578367:R)^2 :=
    pow_le_pow_left₀ (by have := l.ranges.2.2.1; positivity) (by linarith only [bound.2]) _
  have lo := mul_le_mul_of_nonneg_left x l.ranges.1.le
  have hi := mul_le_mul_of_nonneg_left y l.ranges.1.le
  rw [abs_le]
  constructor <;> linarith only [l.A_exact,lo,hi]

theorem right_fits : right.Fits l.B 4 := by
  refine ⟨?_,?_⟩
  · simp only [right,grid]
    norm_num
    exact l.B_close.trans (by norm_num)
  let k : Int := (259294^2+51859^2)*259294^26
  let c : Int := 207435*259294^27+51859^14*259294^14
  have snap : pole^22 ∣ (c-right.m*k:R) := by
    rw [← Int.cast_mul,← Int.cast_sub]
    exact multiple (by decide)
  have high : pole^22 ∣ (51859:R)^28*l.tint := by
    apply dvd_mul_of_dvd_left
    change pole^22 ∣ pole^28
    exact pow_dvd_pow _ (by decide)
  have u : IsUnit (k:R) := int_unit (by decide)
  refine cancel_unit u ?_
  rw [show (k:R)*(l.B-right.m) = (c-right.m*k:R)+51859^28*l.tint by
    unfold c k
    push_cast
    linear_combination l.B_exact]
  exact dvd_add snap high

theorem left_fits : left.Fits l.A 4 := by
  refine ⟨?_,?_⟩
  · simp only [left,grid]
    norm_num
    exact l.A_close.trans (by norm_num)
  have snap : pole^22 ∣ (51859-left.m*right.m^2*259294:R) := by
    have hit := multiple (i := 51859-left.m*right.m^2*259294) (by decide)
    push_cast at hit
    exact hit
  have low := l.right_fits.residue
  have u : IsUnit ((l.B:R)^2*259294) :=
    (l.B_unit.pow 2).mul (by exact_mod_cast int_unit (d := 259294) (by decide))
  refine cancel_unit u ?_
  rw [show l.B^2*259294*(l.A-left.m) =
      (51859-left.m*right.m^2*259294) -
      (l.B-right.m)*(left.m*(l.B+right.m)*259294) by linear_combination l.A_exact]
  exact dvd_sub snap (dvd_mul_of_dvd_left low _)

end Lens

end
end Planar.Sieve
