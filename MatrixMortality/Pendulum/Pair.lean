import MatrixMortality.Pendulum.Interface
import MatrixMortality.SingularReturnFamily

/-!
# Four coordinates and two matrices

The load stores the first coordinate twice. The clock clears the spare
copy on its first tick. If no tick intervenes, unloading projects the
three live coordinates onto the cut plane instead.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock
open scoped Matrix

variable (p : Beacon)

/-- The inverse wait in the coordinates (d+Ex+Dy,x,y). -/
def tickBack : Square (Fin 3) ℚ :=
  !![1,-1,-p.bias p.r*(1+1/p.r); 0,1,0; 0,0,-1/p.r]

private theorem step_back (n : ℕ) : p.tickBack*p.stroke n=p.stroke (n+1) := by
  have hi := p.nonzero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tickBack,stroke,backward,Matrix.mul_apply,Fin.sum_univ_succ,pow_succ] <;>
    field_simp <;> ring

private theorem first_step : p.tickBack*p.origin=p.stroke 0 := by
  have hi := p.nonzero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tickBack,stroke,origin,record,backward,charge,bid,value,toll,call,pulse,speed,gain,
      Matrix.mul_apply,Fin.sum_univ_succ] <;>
    field_simp <;> ring

/-- Fixed physical clock: tick backwards and discard the transient coordinate. -/
def escapement : Square (Fin 4) ℚ :=
  !![1,-1,-p.bias p.r*(1+1/p.r),0; 0,1,0,0; 0,0,-1/p.r,0; 0,0,0,0]

private def stack (A : Square (Fin 3) ℚ) (x : Fin 3 → ℚ) : Matrix (Fin 4) (Fin 3) ℚ :=
  Matrix.of ![A 0,A 1,A 2,x]

/-- The top row of the extrapolated return is saved for use at gap zero. -/
def load := stack p.origin (p.origin 0)

private theorem advance (A : Square (Fin 3) ℚ) (x : Fin 3 → ℚ) :
    p.escapement*stack A x=stack (p.tickBack*A) 0 := by
  ext i j
  fin_cases i <;> simp [escapement,tickBack,stack,Matrix.mul_apply,
    Matrix.vecMul,dotProduct,Fin.sum_univ_succ]

private theorem live (n : ℕ) : p.escapement^(n+1)*p.load=stack (p.stroke n) 0 := by
  induction n with
  | zero => rw [pow_one,load,p.advance,p.first_step]
  | succ n ih => rw [pow_succ',Matrix.mul_assoc,ih,p.advance,p.step_back]

private theorem pure (n : ℕ) : p.escapement^n≠0 := by
  cases n with
  | zero => simp
  | succ n =>
    intro bad
    have eq := congrFun (congrFun (p.live n) 0) 0
    simp [bad,stack,stroke,backward] at eq

namespace Seed
variable {p} (v : Seed p)

/-- At gap zero the saved coordinate makes the correction parallel to the input. -/
def unload : Matrix (Fin 3) (Fin 4) ℚ :=
  !![1,0,0,-1; 0,1,0,1/v.m; 0,0,1,v.Y/v.m]

/-- The physical binary family. -/
def pair := ReturnFamily.pairGenerator p.escapement (p.load*v.unload)

theorem returns : ReturnFamily.returnMatrix p.escapement p.load v.unload=v.waits := by
  funext n
  cases n with
  | zero =>
    rw [ReturnFamily.returnMatrix,pow_zero,Matrix.mul_one,waits,load]
    have := v.Y_pos.ne'
    have := v.m_ne
    ext i j
    fin_cases i <;>
      simp [unload,stack,embed,view,Matrix.mul_apply,Matrix.vecMul,dotProduct,
        Fin.sum_univ_succ] <;> field_simp <;> ring
  | succ n =>
    rw [ReturnFamily.returnMatrix,Matrix.mul_assoc,p.live,waits]
    ext i j
    fin_cases i <;> simp [unload,stack,Matrix.mul_apply,Fin.sum_univ_succ]

theorem pair_iff : IsMortal v.pair ↔ p.Extinct 0 v.bits := by
  rw [pair,ReturnFamily.pairGenerator_isMortal_iff_returnFamily _ _ _ p.pure,
    v.returns,v.waits_iff]
  exact ⟨v.sound,v.complete⟩

end Seed
end MatrixMortality.Echo.Beacon
