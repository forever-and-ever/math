import MatrixMortality.Pendulum.Pivot
import MatrixMortality.Plane

/-!
# The plane of a binary cut

Its determinant detects scalar reachability. For the converse, we
work backwards from vectors that can be killed by an actual product.
No inverses are allowed in the definition.
-/

open scoped Matrix
namespace MatrixMortality.Echo

/-- Some product in the family kills this column. -/
def Kill {α : Type*} (f : α → Plane) (x y : ℚ) : Prop :=
  ∃ A, Plays f A ∧ A *ᵥ ![x,y]=0

namespace Kill
variable {α : Type*} {f : α → Plane} {x y u w : ℚ}

theorem scale (h : Kill f x y) (t : ℚ) : Kill f (t*x) (t*y) := by
  obtain ⟨A,word,gone⟩ := h
  have col : ![t*x,t*y] = t • ![x,y] := by ext i; fin_cases i <;> rfl
  exact ⟨A,word,by rw [col,Matrix.mulVec_smul,gone,smul_zero]⟩

theorem through {A : Plane} (h : Kill f u w) (move : Plays f A)
    (sends : A *ᵥ ![x,y]=![u,w]) : Kill f x y := by
  obtain ⟨B,word,gone⟩ := h
  exact ⟨B*A,word.mul move,by rw [← Matrix.mulVec_mulVec,sends,gone]⟩

end Kill

namespace Beacon.Seed
variable {p : Beacon} (v : Seed p)

/-- Action on the plane, up to the nonzero factor m times the input gain. -/
def blade (w : List ℕ) : Plane :=
  !![v.m-p.charge w, -p.ratio w*(v.Y*p.toll w);
    -p.charge w, p.ratio w*(v.m-v.Y*p.toll w)]

/-- The entries after the extrapolated wait are arbitrary. -/
def moves (w : List ℕ) := v.blade (0::w)

theorem play {w : List ℕ} (e : Entry w) : Plays v.moves (v.blade w) := by
  obtain ⟨t,rfl⟩ := e
  exact Plays.letter t

theorem pass (w : List ℕ) (x y : ℚ) :
    v.blade w *ᵥ ![x,y] =
      ![(v.m-p.charge w)*x-p.ratio w*(v.Y*p.toll w)*y,
        -p.charge w*x+p.ratio w*(v.m-v.Y*p.toll w)*y] := by
  funext i
  fin_cases i <;> simp [blade,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem det (w : List ℕ) :
    (v.blade w).det=p.ratio w*v.m*(v.m-(p.charge w+v.Y*p.toll w)) := by
  simp [blade,Matrix.det_fin_two]
  ring

theorem sound (h : IsMortal v.moves) : p.Extinct 0 v.bits := by
  by_contra bad
  refine not_isMortal_of_forall_isUnit _ (fun w => ?_) h
  rw [moves,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det]
  exact mul_ne_zero (mul_ne_zero (p.ratio_ne _) v.m_ne)
    (sub_ne_zero.mpr (fun eq => bad (v.reflect eq.symm)))

theorem kernel {w : List ℕ} (e : Entry w) (hit : p.Hit v.m v.Y w)
    {x y : ℚ} (align : p.ratio w*y=x) : Kill v.moves x y := by
  refine ⟨_,v.play e,?_⟩
  unfold Hit at hit
  rw [pass,← align]
  funext i
  fin_cases i <;> simp
  · linear_combination -p.ratio w*y*hit
  · linear_combination -p.ratio w*y*hit

theorem mortal {w : List ℕ} (e : Entry w) (hit : p.Hit v.m v.Y w)
    (line : Kill v.moves (v.m-p.charge w) (-p.charge w)) : IsMortal v.moves := by
  obtain ⟨B,b,kill⟩ := line
  have one : B *ᵥ ![v.m-p.charge w,-p.charge w] = 0 := kill
  have zero : B*v.blade w=0 := by
    have right : ![-p.ratio w*(v.Y*p.toll w),p.ratio w*(v.m-v.Y*p.toll w)] =
        (-p.ratio w) • ![v.m-p.charge w,-p.charge w] := by
      unfold Hit at hit
      funext i
      fin_cases i <;> simp [show v.Y*p.toll w=v.m-p.charge w by linarith]
    ext i j
    fin_cases j
    · exact congrFun one i
    · have last : B *ᵥ ![-p.ratio w*(v.Y*p.toll w),p.ratio w*(v.m-v.Y*p.toll w)]=0 := by
        rw [right,Matrix.mulVec_smul,kill,smul_zero]
      exact congrFun last i
  exact Plays.mortal (zero ▸ b.mul (v.play e))

end Beacon.Seed
end MatrixMortality.Echo
