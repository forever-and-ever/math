import MatrixMortality.Pendulum.Kill
import MatrixMortality.FreeMonoidReturn

/-!
# The three-dimensional interface

Work in the coordinate d+Ex+Dy, so that the target is the plane
with first coordinate zero. The ordinary data matrices are inverses;
their products therefore read waits in written order. Projection along
the input column gives exactly the planar action.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock
open scoped Matrix

variable (p : Beacon)

/-- Inverse of a single ordinary wait and commit. -/
def stroke (k : ℕ) :=
  backward (k+(p.r-1)*p.readout p.scale 0)
    (p.b*(-p.r)^k+(1+(-p.r)^k)*p.bias p.r) p.r (-(-p.r)^k)

/-- The inverse passage including its initial extrapolated wait. -/
def record (w : List ℕ) :=
  backward (p.charge w) (-p.toll w) (p.r^w.length) (p.speed w)

/-- Value at the extrapolated wait before the transient correction. -/
def origin := p.record [0]

theorem ordinary (w : List ℕ) : p.origin * wordProduct p.stroke w=p.record (0::w) := by
  induction w using List.reverseRecOn with
  | nil => simp [origin]
  | append_singleton w k ih =>
    have nz := p.nonzero
    rw [wordProduct_append,← mul_assoc,ih,wordProduct_cons,wordProduct_nil,mul_one,
      show 0::(w++[k])=(0::w)++[k] from rfl,
      record,record,stroke,backward_mul _ _ _ _ _ _ _ _ (pow_ne_zero _ nz)
        (p.speed_ne _) nz (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr nz))),
      charge_append,toll_append,speed_append,List.length_append,List.length_singleton,pow_succ]
    simp only [value,gain_cons,pulse,show gain p.r []=1 by simp [gain],
      mul_one,mul_zero,add_zero,sub_zero]
    congr 1 <;> ring

private theorem ordinary_live : ¬IsMortal p.stroke := by
  have fixed (n : ℕ) : p.stroke n *ᵥ ![1,0,0] = ![1,0,0] := by
    funext i
    fin_cases i <;> simp [stroke,backward,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  rintro ⟨w,_,zero⟩
  exact wordProduct_ne_zero_of_fixed _ _ fixed (by
    intro h
    have eq := congrFun h 0
    norm_num at eq) w zero

namespace Seed
variable {p} (v : Seed p)

/-- Include the plane, undoing the scaling on the third coordinate. -/
def embed : Matrix (Fin 3) (Fin 2) ℚ := !![0,0; 1,0; 0,v.Y]

/-- Project parallel to the initial column (−m,1,Y). -/
def view : Matrix (Fin 2) (Fin 3) ℚ := !![1/v.m,1,0; 1/v.m,0,1/v.Y]

/-- Replace the extrapolated return by a rank-two cut. -/
def waits : ℕ → Square (Fin 3) ℚ
  | 0 => v.embed*(v.view*p.origin)
  | n+1 => p.stroke n

private theorem crossing (w : List ℕ) :
    (v.m*p.r^w.length) • (v.view*p.record w*v.embed)=v.blade w := by
  have := v.m_ne
  have := v.Y_pos.ne'
  have := p.speed_ne w
  have := p.nonzero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [view,embed,record,backward,blade,ratio] <;> field_simp <;> ring

private theorem compressed (w : List ℕ) :
    (v.m*p.r^(0::w).length) • FreeMonoidReturn.returnMatrix p.stroke v.embed
      (v.view*p.origin) w = v.moves w := by
  rw [FreeMonoidReturn.returnMatrix,Matrix.mul_assoc v.view,p.ordinary,v.crossing]
  rfl

theorem waits_iff : IsMortal v.waits ↔ IsMortal v.moves := by
  let e : ℕ ≃ ℕ ⊕ Unit := natEquivOption.trans (Equiv.optionEquivSumPUnit _)
  have labels : InterfaceCompression.generator p.stroke (fun _ : Unit => v.embed)
      (fun _ : Unit => v.view*p.origin) ∘ e = v.waits := by
    funext n
    cases n <;> rfl
  rw [← labels,isMortal_comp_equiv,FreeMonoidReturn.physical_isMortal_iff_returnFamily,
    or_iff_right p.ordinary_live,← funext v.compressed]
  exact (isMortal_smulMatrix_iff (fun w : List ℕ => v.m*p.r^(0::w).length)
    (fun _ => mul_ne_zero v.m_ne (pow_ne_zero _ p.nonzero)) _).symm

end Seed
end MatrixMortality.Echo.Beacon
